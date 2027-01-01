"""Build docs/results-graph.json: every labelled result of the addenda (Theorem, Lemma, Corollary, Proposition, Observation,
Conjecture), where it is stated, its status, and the earlier results its statement and proof cite.
Written by Claude Opus 5.5 (4 Dec 2026). Run from the repository root:  python3 tools/results_graph.py
The extraction reads prose, so it is approximate: a reference that is not by name ("the lemma above") is missed, and a letter label
(Lemma L, Proposition M) without "of vNN" (or a version written before it, "`v19` Lemma B") is resolved to the nearest earlier declaration and marked as a guess."""
import re, json, glob, os, datetime
KINDS = r'(Theorem|Lemma|Corollary|Proposition|Observation|Conjecture)'
KPL = {'Theorems': 'Theorem', 'Lemmas': 'Lemma', 'Corollaries': 'Corollary', 'Propositions': 'Proposition', 'Observations': 'Observation', 'Conjectures': 'Conjecture'}
LAB = r"[A-Za-zΑ-Ωα-ωΦΨ]?[0-9]*[A-Za-z]?[′']?"        # 89, P56, M8, L, Y′, 15′, 3.1 is excluded below
DECL = re.compile(r"\*\*" + KINDS + r" (" + LAB + r")(?=[ .*(:,])(.{0,400}?)\*\*")
REF1 = re.compile(r"\b" + KINDS + r" (" + LAB + r")(?=[\s.,;:)(]|$)(?: \(([ivx]+|[a-e])\))?(?: of (v\d+))?")
REFN = re.compile(r"\b(Theorems|Lemmas|Corollaries|Propositions|Observations|Conjectures) ((?:" + LAB + r")(?:(?:, | and | or |–)" + LAB + r")*)(?: of (v\d+))?")
# "Theorem 5.1", "Corollary 1.8", "Theorem 14.3.7": numbers in other papers and books, not our Theorem 5, 1, 14. A dotted label
# is a part of one of our results only where our result numbers its parts: labels with a letter prefix (Lemma P17.3,
# Corollary B.3 of v63) and Theorem 48 (Theorem 48.1 to 48.4 in v65, v66). Checked against every dotted reference in the
# addenda on 6 Dec 2026 (Claude Opus); add a label here if a later result numbers its parts.
DOTTED_PARTS = {('Theorem', '48')}
PRE_V = re.compile(r"`?(v\d+)`?\s+$")
def pre_v(text, start):
    """the version written before a reference: '`v19` Lemma B', 'v19 Lemma B' (equivalent to 'Lemma B of v19')"""
    m = PRE_V.search(text[max(0, start - 10):start])
    return m.group(1) if m else None
class _Ref:
    """a REF1 match whose group(4) ('of vNN') falls back to a version written before the reference"""
    def __init__(self, m, text): self.m, self.pv = m, pre_v(text, m.start())
    def group(self, i): return self.m.group(i) if i != 4 else (self.m.group(4) or self.pv)
    def start(self, *a): return self.m.start(*a)
    def end(self, *a): return self.m.end(*a)
def refn(text):
    """REFN matches as (kind word, labels, version), with a version written before the reference as fallback"""
    for m in REFN.finditer(text):
        yield m.group(1), m.group(2), (m.group(3) or pre_v(text, m.start()))
def ref1(text):
    for m in REF1.finditer(text):
        if re.match(r'\.\d', text[m.end(2):m.end(2) + 2]) and re.fullmatch(r'\d+', m.group(2)) and (m.group(1), m.group(2)) not in DOTTED_PARTS:
            continue
        yield _Ref(m, text)
HEAD = re.compile(r"^#{1,4} ")
def norm(lab): return lab.replace("'", "′")
def status_of(paren, kind):
    p = paren.lower()
    lead = p.strip()
    if lead.startswith('proved, given') or lead.startswith('proved given'): return 'proved-given'
    if lead.startswith('proved'): return 'proved'
    p = re.sub(r'\b(not|un)\s*proved\b|\bnot yet proved\b|\bwithout (?:a )?proof\b', 'unproved', p)   # "verified; not proved" is not "proved"
    for key, st in (('conjecture', 'conjecture'), ('unproved', 'verified'), ('proved, given', 'proved-given'), ('proved', 'proved'), ('classical', 'classical'),
                    ('literature', 'literature'), ('from memory', 'from-memory'), ('derivation', 'derivation'), ('heuristic', 'heuristic'),
                    ('verified', 'verified'), ('not proved', 'verified'), ('numerical', 'verified')):
        if key in p: return st
    if kind == 'Observation': return 'verified'
    if kind == 'Conjecture': return 'conjecture'
    return 'stated'
files = sorted(glob.glob('docs/addendum-v*.md'), key=lambda f: int(re.search(r'v(\d+)', f).group(1)))
nodes, order = {}, []                          # id -> node
block_summary = []; cur_summary = [False]     # whether a block of text is in the summary (§0) of its addendum
decl_index = {}                                # (kind, label) -> list of (vnum, id) in order
blocks = []                                    # (id, vnum, text) to scan for references
check_text, titles = {}, {}
upgrades = []                                  # (id, v, text): a result whose label names an earlier result it turns into a theorem
fulltext = {}
for f in files:
    v = int(re.search(r'v(\d+)', f).group(1))
    raw = open(f, encoding='utf-8').read(); fulltext[v] = raw
    lines = raw.split('\n')
    titles[v] = re.sub(r'^# Mock theta search: addendum v?\d* ?', '', lines[0]).strip(' ()')[:300] if lines else ''
    # the check note: its first paragraph and what follows it (lists, further paragraphs of the same note) up to the
    # labels, the notation or the first heading or rule
    ck = []
    for i, l in enumerate(lines):
        if not l.startswith('**Independent check'): continue        # also '**Independent check and literature comparison**' (v53)
        ck.append(l)
        for l2 in lines[i + 1:]:
            if re.match(r'(Labels|Notation)\b|#|---|\*\*(Independent check|Update|Correction|Stress|Literature)', l2): break
            ck.append(l2)
    # a clause that says what was NOT checked ("Not checked: Corollaries E, F", "Theorem 9 was not recomputed") names
    # results that are not checked; drop it unless it also says that something was read
    # ranges of labels ("Lemmas P20–P22") stand for each label in them
    def _expand(m):
        kind, pre, a, b = m.group(1), m.group(2), int(m.group(3)), int(m.group(4))
        return kind + ' ' + ', '.join(pre + str(i) for i in range(a, b + 1)) if 0 < b - a < 30 else m.group(0)
    joined = re.sub(r'\b(Lemmas|Theorems|Corollaries|Propositions|Observations) ([A-Z]?)(\d+)\s*[–-]\s*\2(\d+)\b', _expand, ' '.join(ck))
    cl = re.split(r'(?<=[.;])\s+', joined)
    cl = [c for c in cl if not (re.search(r'\b[Nn]ot (checked|recomputed|tested|reached|rechecked|re-derived|computed)\b', c)
                               and not re.search(r'\bread\b', c))]
    check_text[v] = ' '.join(cl)
    in_summary = False; cur = None; buf = []; seen_head = False
    # letter labels restated in this addendum: '**Lemma L (v19 §2), completed.**', '**Theorem Z at a = ½ (proved in v12, v18).**'
    restated = {}
    for mm in DECL.finditer(raw):
        if re.search(r'\d', mm.group(2)): continue
        rv = re.match(r"\s*\((v\d+)", mm.group(3)) or re.search(r"\(proved in (?:v\d+, )*(v\d+)\)", mm.group(3))
        if not rv: continue
        cands = [x for w, x in decl_index.get((mm.group(1), norm(mm.group(2))), []) if w <= int(rv.group(1)[1:])]
        if cands and nodes[cands[-1]]['v'] < v: restated[(mm.group(1), norm(mm.group(2)))] = cands[-1]
    def flush():
        if cur is not None: blocks.append((cur, v, '\n'.join(buf))); block_summary.append(cur_summary[0])
    for i, line in enumerate(lines):
        if HEAD.match(line) and not line.startswith('# '):
            seen_head = True
        if HEAD.match(line):
            in_summary = bool(re.match(r'^## 0\.', line)) or 'Summary' in line
            flush(); cur = None; buf = []
            continue
        if line.startswith('**Independent check**') or line.startswith('**Later remark'):
            flush(); cur = None; buf = []; continue
        m = DECL.search(line) if seen_head else None
        if m and re.match(r"\s*(?:\((?:[ivx]+|[a-e])\)\s*)?of v\d+", m.group(3)): m = None   # '**Lemma F of v16, ...**' refers to an earlier result
        if m and (m.group(1), norm(m.group(2))) in restated:   # a restatement of an earlier result (pre-scan below)
            tgt = restated[(m.group(1), norm(m.group(2)))]
            if v not in nodes[tgt]['also']: nodes[tgt]['also'].append(v)
            m = None
        if m and (line.lstrip().startswith('**') or re.match(r'^\s*(\d+\.|-)\s+\*\*', line)) and '.' not in m.group(2):
            kind, lab, rest = m.group(1), norm(m.group(2)), m.group(3)
            if lab == '' or re.match(r'^\d+\.\d', lab): continue
            paren = rest[rest.find('(') + 1:] if '(' in rest else ''
            key = (kind, lab)
            numbered = bool(re.search(r'\d', lab))
            nid = None
            if key in decl_index and (numbered or any(vv == v for vv, _ in decl_index[key])):
                nid = decl_index[key][0][1] if numbered else [x for vv, x in decl_index[key] if vv == v][0]
            if nid is None:
                if not line.lstrip().startswith('**') and not in_summary and not paren:
                    continue
                nid = f'{kind} {lab}' + ('' if numbered else f' (v{v})')
                if nid in nodes: nid = f'{kind} {lab} (v{v})'
                nodes[nid] = dict(id=nid, kind=kind, label=lab, v=v, status=status_of(paren, kind), paren=paren.strip(' ).')[:300],
                                  text='', also=[], deps=[], guess=[], checked=False, stress=[])
                decl_index.setdefault(key, []).append((v, nid)); order.append(nid)
            else:
                if v != nodes[nid]['v'] and v not in nodes[nid]['also']: nodes[nid]['also'].append(v)
                st = status_of(paren, kind)
                if v == nodes[nid]['v'] and nodes[nid]['status'] in ('stated', 'verified') and st not in ('stated',): nodes[nid]['status'] = st
            seg = paren.split(';')[0]
            if re.match(r'\s*' + KINDS + r's? ', seg + ' ') or re.match(r'\s*(Observations|Conjectures|Propositions|Lemmas|Theorems) ', seg):
                upgrades.append((nid, v, seg))
            flush(); cur = nid; buf = [line]; cur_summary[0] = in_summary
            if not nodes[nid]['text'] or (not in_summary and nodes[nid].get('_from_summary') and v == nodes[nid]['v']):
                if nodes[nid]['text'] and not in_summary: nodes[nid]['paren'] = paren.strip(' ).')[:300]
                nodes[nid]['_from_summary'] = in_summary
                body = [line] + [l for l in lines[i + 1:i + 6] if l.strip() and not HEAD.match(l)][:3]
                t = re.sub(r'\s+', ' ', ' '.join(body))
                nodes[nid]['text'] = t[:900]
            continue
        if cur is not None: buf.append(line)
    flush()
def resolve(kind, lab, ofv, here_v):
    lab = norm(lab); key = (kind, lab)
    if key not in decl_index: return None, False
    cands = decl_index[key]
    if ofv:
        vv = int(ofv[1:]); c = [x for w, x in cands if w == vv]
        if c: return c[0], False
        c = [x for w, x in cands if w <= vv]
        return (c[-1], True) if c else (None, False)
    numbered = bool(re.search(r'\d', lab))
    if numbered: return cands[0][1], False
    c = [x for w, x in cands if w == here_v]
    if c: return c[0], False
    c = [x for w, x in cands if w < here_v]
    return (c[-1], True) if c else (None, False)
# within one addendum, a letter label that is cited once with "of vNN" means that addendum wherever it is cited without it
alias = {}
for nid, v, text in blocks:
    for m in ref1(text):
        if m.group(4) and not re.search(r'\d', m.group(2)): alias.setdefault(v, {})[(m.group(1), norm(m.group(2)))] = m.group(4)
    for kw, labs, ofv_n in refn(text):
        if ofv_n:
            for lab in re.split(r', | and | or |–', labs):
                if lab and not re.search(r'\d', lab): alias.setdefault(v, {})[(KPL[kw], norm(lab))] = ofv_n
# statuses of the parts: "(a) (proved, given Theorem 68) …  (b) (derivation; verified) …" inside the statement
PART = re.compile(r"(?:^|[\s—–-])\(([a-h]|i{1,3}|iv|v|vi{0,3})\)\s*(?:\*\*)?\((?:(?:(?!proved|derivation|verified|heuristic|classical)[^;()]){0,40};\s*)?((?:proved|derivation|verified|heuristic|classical|conjecture|from memory|literature|not proved)[^()]{0,200}?(?:\([^()]*\)[^()]{0,100}?)*)\.?\)")
for nid, v, text in blocks:
    if v != nodes[nid]['v']: continue
    head = text[:2500]
    for m in PART.finditer(head):
        lab = m.group(1); st = status_of(m.group(2), nodes[nid]['kind'])
        if not any(p[0] == lab for p in nodes[nid].setdefault('parts', [])): nodes[nid]['parts'].append([lab, st, m.group(2)[:120]])
RANK = {'proved': 0, 'classical': 1, 'literature': 1, 'proved-given': 2, 'from-memory': 3, 'verified': 4, 'derivation': 5, 'heuristic': 5, 'conjecture': 6}
for n in nodes.values():
    ps = n.get('parts') or []
    sts = {p[1] for p in ps}
    soft = {'verified', 'derivation', 'heuristic', 'conjecture', 'from-memory'}
    if len(sts) > 1 and sts & soft and sts - soft: n['status'] = 'mixed'
    elif len(sts) > 1 and not sts & soft: n['status'] = 'proved-given' if 'proved-given' in sts else 'proved'
    elif len(sts) > 1: n['status'] = max(sts, key=lambda x: RANK.get(x, 4))
    elif len(sts) == 1 and n['status'] == 'stated': n['status'] = sts.pop()
    elif n['status'] in ('proved', 'proved-given') and re.search(r'\bverified (?:below|above|only|at)\b', n['paren']): n['status'] = 'mixed'
# no status in the label: if a proof follows the statement in the same block, record "proved" as inferred
for nid, v, text in blocks:
    n = nodes[nid]
    if n['status'] == 'stated' and v == n['v'] and re.search(r'\*Proof[.*]|\*\*Proof[.*]|^Proof\.', text, re.M):
        n['status'] = 'proved'; n['inferred'] = True
edges = set(); guesses = set(); proof_edges = set()
def same_addendum_later(tgt, nid):
    # A reference to a result of the same addendum that is stated after the citing one is a forward mention, not a
    # dependency ("see §3"), by the order of first mention; the exception is below (references inside a proof).
    return order.index(tgt) > order.index(nid)
def later_sentences_removed(text, v):
    # In the body of a result, a sentence or a parenthesis that names a later addendum reports later work ('is proved
    # in v83 by a different route: ... Lemma U0 of v31 ...', 'v96 proves M10: ... Proposition M of v24', 'With v73,
    # Theorem 63 holds given ...', '(Theorem 116 of v106, Observation M14 of v103)'); the results it names belong to
    # that later work or to another result, not to the result whose text it stands in, and are left out.  The bold
    # header of the result is kept whole: its label says what the result rests on ('proved, given Corollary 8 of v104,
    # Theorem 118 of v107'; 'proved in v73: it is the first form of Theorem 49 of v65').  Sentences are split at '.'
    # only: a clause after ':' or ';' belongs to the report it continues ('is proved in v83 by a different route: the
    # difference equations ..., Lemma U0 of v31'; 'Done in v91 (...); it does not remove Theorem 64').
    def later(u): return any(int(x or y) > v for x, y in re.findall(r'addendum-v(\d+)\.md|\bv(\d+)\b', u))
    h = re.match(r'\s*(?:\d+\.\s*)?\*\*.*?\*\*', text, re.S)
    head, body = (text[:h.end()], text[h.end():]) if h else ('', text)
    out = [head]
    for sent in re.split(r'(?<=\.)\s+|\n', body):
        if later(sent): continue
        out.append(re.sub(r'\([^()]*\)', lambda m: '()' if later(m.group(0)) else m.group(0), sent))
    return ' '.join(out)
for (nid, v, text), from_summary in zip(blocks, block_summary):
    refs = []
    text = later_sentences_removed(text, v)
    # In the body, the statement and proof of a result end at its first ∎; a result of the same addendum named there is
    # used by the proof even when it is stated further down (a summary may name a theorem before its lemmas, and a
    # proof may cite a lemma of a later section). Text after the ∎ (remarks, checks) and summary blocks keep the order rule.
    cut = text.find('∎') if not from_summary else -1
    parts = [(text[:cut], True), (text[cut:], False)] if cut >= 0 else [(text, False)]
    for chunk, in_proof in parts:
        for m in ref1(chunk): refs.append((m.group(1), m.group(2), m.group(4), in_proof))
        for kw, labs, ofv_n in refn(chunk):
            kind = KPL[kw]
            for lab in re.split(r', | and | or |–', labs): refs.append((kind, lab, ofv_n, in_proof))
    for kind, lab, ofv, in_proof in refs:
        if not lab or re.match(r'^\d+\.\d', lab): continue
        if not ofv and not re.search(r'\d', lab) and (kind, norm(lab)) not in [(k, l) for (k, l) in decl_index if any(w == v for w, _ in decl_index[(k, l)])]:
            ofv = alias.get(v, {}).get((kind, norm(lab)))
        tgt, guess = resolve(kind, lab, ofv, v)
        if tgt is None or tgt == nid: continue
        if nodes[tgt]['v'] > nodes[nid]['v']: continue          # forward mentions (later remarks, "see v120") are not dependencies
        if nodes[tgt]['v'] == nodes[nid]['v'] and not in_proof and same_addendum_later(tgt, nid): continue
        edges.add((nid, tgt))
        if in_proof and nodes[tgt]['v'] == nodes[nid]['v'] and same_addendum_later(tgt, nid): proof_edges.add((nid, tgt))
        if guess: guesses.add((nid, tgt))
# Two results of one addendum that name each other: the forward reference from a proof wins over a mention in a remark;
# if both references are in proofs, the earlier rule (by order of first mention) decides, as before.
for a, b in list(edges):
    if (b, a) in edges and (a, b) in proof_edges and (b, a) not in proof_edges:
        edges.discard((b, a)); guesses.discard((b, a))
for a, b in list(proof_edges):
    if (b, a) in edges and (a, b) in edges:
        edges.discard((a, b)); guesses.discard((a, b))
proves = set()
for nid, v, seg in upgrades:
    refs = [(m.group(1), m.group(2), m.group(4)) for m in ref1(seg)]
    for kw, labs, ofv_n in refn(seg):
        refs += [(KPL[kw], lab, ofv_n) for lab in re.split(r', | and | or |–', labs)]
    for kind, lab, ofv in refs:
        tgt, _ = resolve(kind, lab, ofv, v)
        if tgt and tgt != nid and nodes[tgt]['v'] <= v: proves.add((nid, tgt))
def credit_v(raw, pos, v):
    """The addendum to credit with a proof stated at raw[pos] in addendum v: a later remark ('`addendum-v106.md` proves ...,
    so Observation M14 is a theorem'; 'proved in v106'; 'a theorem by v61') names the addendum where the proof is; otherwise v itself."""
    a = max(raw.rfind('. ', 0, pos), raw.rfind('\n', 0, pos)) + 1
    b = min([i for i in (raw.find('. ', pos), raw.find('\n', pos)) if i >= 0] or [len(raw)])
    named = [int(x or y) for x, y in re.findall(r'addendum-v(\d+)\.md|\b(?:in|by|of) v(\d+)\b', raw[a:b]) if int(x or y) > v]
    return named[0] if named else v
# "Observation X (of vNN) is a theorem / becomes a theorem / proved ... (Theorem N" in the text of a later addendum
for v, raw in fulltext.items():
    for m in re.finditer(r"\b(Observation|Conjecture) ([A-Z]?[0-9]+[′']?)(?: of (v\d+))? (?:is a theorem|becomes a theorem|proved)([^.\n]{0,120})", raw):
        tgt, _ = resolve(m.group(1), m.group(2), m.group(3), v)
        if not tgt or nodes[tgt]['v'] > v: continue
        t = re.search(r"Theorem (\d+[′']?)(?: of (v\d+))?", m.group(4))
        thm = resolve('Theorem', t.group(1), t.group(2), v)[0] if t else None
        if thm and thm != tgt: proves.add((thm, tgt))
        elif not thm and v != nodes[tgt]['v']:
            cv = credit_v(raw, m.start(), v); nodes[tgt].setdefault('provedIn', [])
            if cv not in nodes[tgt]['provedIn']: nodes[tgt]['provedIn'].append(cv)
# "Lemma L of v40 is proved", "**Proposition L of v72 (proved).**" (any kind) in a later addendum: proved later, unless a theorem proves it by name
for v, raw in fulltext.items():
    for m in re.finditer(r"\b" + KINDS + r" (" + LAB + r") of (v\d+)(?: (?:is|are) (?:now )?proved\b|\*{0,2} \(proved\b)", raw):
        tgt, _ = resolve(m.group(1), norm(m.group(2)), m.group(3), v)
        if tgt and nodes[tgt]['v'] < v and nodes[tgt]['status'] in ('verified', 'derivation', 'heuristic', 'conjecture', 'stated', 'from-memory', 'literature'):
            cv = credit_v(raw, m.start(), v); nodes[tgt].setdefault('provedIn', [])
            if cv not in nodes[tgt]['provedIn']: nodes[tgt]['provedIn'].append(cv)
# lists in the label: "Theorem 103 (Observations M8 of v92 and M9 of v93, hence M2 of v85; ...)"
for nid, v, seg in upgrades:
    if re.match(r'\s*(Observations|Observation)\b', seg):
        for m in re.finditer(r"\b([A-Z]\d+[′']?)(?: of (v\d+))?", seg):
            tgt, _ = resolve('Observation', m.group(1), m.group(2), v)
            if tgt and tgt != nid and nodes[tgt]['v'] <= v: proves.add((nid, tgt))
for v, raw in fulltext.items():
    # "M4 and M5 of v86 are theorems", "Observations S1, S2 are theorems"
    for m in re.finditer(r"(?:Observations? )?((?:[A-Z]\d+[′']?)(?:(?:, | and )[A-Z]\d+[′']?)*)(?: of (v\d+))? (?:are|is|become|becomes) (?:now )?(?:a )?theorems?", raw):
        for lab in re.split(r', | and ', m.group(1)):
            tgt, _ = resolve('Observation', lab, m.group(2), v)
            if tgt and nodes[tgt]['v'] < v:
                cv = credit_v(raw, m.start(), v); nodes[tgt].setdefault('provedIn', [])
                if cv not in nodes[tgt]['provedIn']: nodes[tgt]['provedIn'].append(cv)
    # sentences that end in "are theorems" or "is exact": every "Observation X of vNN" in them
    for sent in re.split(r'(?<=[.;:])\s', raw):
        if re.search(r"\b(?:are|is|become|becomes) (?:now )?(?:a )?theorems?\b|\bis exact\b", sent):
            for m in re.finditer(r"Observation ([A-Z]?\d+[′']?|[A-Z][′']?) of (v\d+)", sent):
                tgt, _ = resolve('Observation', m.group(1), m.group(2), v)
                if tgt and nodes[tgt]['v'] < v:
                    named = [int(x or y) for x, y in re.findall(r'addendum-v(\d+)\.md|\b(?:in|by|of) v(\d+)\b', sent) if int(x or y) > v]
                    cv = named[0] if named else v
                    nodes[tgt].setdefault('provedIn', [])
                    if cv not in nodes[tgt]['provedIn']: nodes[tgt]['provedIn'].append(cv)
    # "**Observation M16 (...)** ... **Theorem 119 (proved" on one line: the theorem proves the observation
    for line in raw.split('\n'):
        mo = re.search(r"\*\*Observation ([A-Z]?\d+[′']?) \(", line); mt = re.search(r"\*\*Theorem (\d+[′']?) \(proved", line)
        if mo and mt and mo.start() < mt.start():
            a, _ = resolve('Theorem', mt.group(1), None, v); b, _ = resolve('Observation', mo.group(1), None, v)
            if a and b: proves.add((a, b))
SOFT = ('verified', 'derivation', 'heuristic', 'conjecture', 'stated')
proves = {(a, b) for a, b in proves if nodes[a]['kind'] not in ('Observation', 'Conjecture')
          and (nodes[b]['kind'] in ('Observation', 'Conjecture') or nodes[b]['status'] in SOFT)}
for a, b in sorted(proves, key=lambda e: (str(e[0]), str(e[1]))):   # sorted: a set's order varies between runs
    edges.discard((a, b)); guesses.discard((a, b))
    nodes[a].setdefault('proves', []).append(b); nodes[b].setdefault('provedBy', []).append(a)
for a, b in edges:
    nodes[a]['deps'].append(b)
    if (a, b) in guesses: nodes[a]['guess'].append(b)
# checks and stress tests
for nid, n in nodes.items():
    for v in [n['v']] + n['also']:
        t = check_text.get(v, '')
        # (?![\w′']) rather than \b at the end: a label ending in a prime (Lemma R3′) has no word boundary after it
        if t and re.search(r'\b' + re.escape(n['kind']) + r's? (?:[^.]{0,40}?\b)?' + re.escape(n['label']) + r'(?![\w′])', t): n['checked'] = True
for f in sorted(glob.glob('docs/psi-star-stress-test-v*.md')):
    if 'brief' in f: continue
    rnd = re.search(r'-v(\w+)\.md', f).group(1)
    t = open(f, encoding='utf-8').read()
    for nid, n in nodes.items():
        pat = r'\b' + re.escape(n['kind']) + r' ' + re.escape(n['label']) + r'\b'
        if re.search(pat, t): n['stress'].append(rnd)
# ---------------- status from the status table (psi_star/theorems/status_table.py, maintained with the addenda): the authority
# for how a label is read. Its reading part is executed here (not the part that writes docs/status-table-v1.md).
ST = {}
try:
    src = open('psi_star/theorems/status_table.py', encoding='utf-8').read()
    src = src[:src.index('# ---------------------------------------------------------------- write')]
    ns = {'__file__': os.path.abspath('psi_star/theorems/status_table.py'), '__name__': 'status_table_read'}
    exec(compile(src, 'status_table.py', 'exec'), ns)
    for (vv, kind, name), it in ns['items'].items(): ST[(vv, kind, norm(name))] = it
except Exception as e:
    print('status table not read:', e)
CLS = {'proved': 'proved', 'proved, given': 'proved-given', 'proved in part': 'mixed', 'derivation': 'derivation', 'numerical': 'verified',
       'classical / literature': 'classical', 'inference': 'heuristic', 'no label in the header': 'stated'}
nfrom = 0
for n in nodes.values():
    it = ST.get((n['v'], n['kind'], n['label']))
    if not it: n['status_src'] = 'map'; continue
    nfrom += 1
    own = n['status']; n['status'] = CLS.get(it['cls'], 'stated'); n['status_src'] = 'table'
    n['table_label'] = (it.get('label') or '')[:300]; n['table_basis'] = it.get('basis', '')
    if it.get('superseded'): n['superseded'] = True   # status_table.py: the label begins with 'superseded'; status keeps the class that follows
    # where the parts carry different statuses and one of them is not proved, show that on top of the table's reading
    sts = {pp[1] for pp in (n.get('parts') or [])}
    if n['status'] in ('proved', 'proved-given') and sts & {'verified', 'derivation', 'heuristic', 'conjecture', 'from-memory'}:
        n['status'] = 'mixed'; n['mixed_note'] = 'status table: ' + it['cls'] + '; one part is not proved'
    if own == 'mixed' and n['status'] in ('proved', 'proved-given') and not n.get('parts'):
        n['status'] = 'mixed'; n['mixed_note'] = 'status table: ' + it['cls'] + '; the label limits a part'
    n.pop('inferred', None)
    if it.get('basis') == 'proof': n['inferred'] = True
print('status taken from the status table for', nfrom, 'of', len(nodes), 'results')
# Topic lanes for the map: consecutive ranges of addenda (edit when a new strand starts; later addenda fall into the last lane),
# with single addenda moved to an earlier lane in TOPIC_OF_ADDENDUM
TOPICS = [(2, 9, 'ψ*: identities and laws'), (10, 17, 'The exact formula'), (18, 29, 'The z-family, roots of unity'),
          (30, 42, 'State-integral matrix, SL₂(ℤ), sign twist'), (43, 50, 'Odd-even partitions'),
          (51, 56, 'The other side: false theta functions'), (57, 67, 'The sign twist below the axis'),
          (68, 78, 'Laws on the theta group, cusps'), (79, 91, 'q-Borel sums: the family below the axis'),
          (92, 98, 'The Maass forms of BLR, k = 1'), (99, 108, 'BLR for general k: the components'),
          (109, 124, 'The remaining relation: double sums, tetrahedron'),
          (125, 142, 'k = 3, 4: the collapse and the minimal-model characters'),
          (143, 158, 'Every k: the proof, lattice values as moments'),
          (159, 10**6, 'The rank-2 census: saddle volumes, the classes without volume')]
# Addenda that belong to an earlier strand although they come later (audits and late proofs)
TOPIC_OF_ADDENDUM = {126: 'The remaining relation: double sums, tetrahedron',      # audit of v121–v124
                     127: 'The remaining relation: double sums, tetrahedron',      # note on v126
                     128: 'BLR for general k: the components',                     # φ_α, ψ_m of Theorem 113
                     129: 'State-integral matrix, SL₂(ℤ), sign twist',             # Proposition Q (iv) of v30
                     130: 'Laws on the theta group, cusps',                        # Theorem 69 (b) of v74
                     189: 'Odd-even partitions',                                   # the parity term of OE(n), v43–v49
                     190: 'Odd-even partitions',                                   # the same to every order
                     192: 'Odd-even partitions',                                   # Conjecture 2 of the note (v47)
                     194: 'ψ*: identities and laws',                               # identity (VII) of v8
                     195: 'BLR for general k: the components',                     # Observation M12 of v101
                     196: 'BLR for general k: the components',                     # the rule for F₂, F₄ (v101 §6)
                     197: 'BLR for general k: the components',                     # lattice values of k = 1, P₁, P₃
                     198: 'BLR for general k: the components',                     # the second family for every k
                     199: 'BLR for general k: the components',                     # the recurrence (R) of v198
                     200: 'BLR for general k: the components',                     # M78 of v196 for every k
                     201: 'The Maass forms of BLR, k = 1',                         # Theorem 103 of v96 by power series
                     202: 'BLR for general k: the components',                     # the middle rows of v198
                     203: 'BLR for general k: the components',
                     204: 'BLR for general k: the components',                     # the second family as Maass forms
                     205: 'BLR for general k: the components',
                     206: 'The Maass forms of BLR, k = 1',
                     207: 'The Maass forms of BLR, k = 1',                         # the companions of sigma in Q(sqrt 2), Q(sqrt 3)
                     208: 'The Maass forms of BLR, k = 1',                         # three series for the ideals of Q(sqrt 5)
                     209: 'BLR for general k: the components',                     # second family as a 6k(k+1)-component SL_2(Z) vector
                     210: 'Odd-even partitions',                                   # arc integral replaced by cut Bessel series M
                     211: 'Odd-even partitions',                                   # Conjecture 1 with both series cut
                     212: 'Odd-even partitions',                                   # explicit cuts and O(e^{0.994 sqrt n}) error
                     213: 'Odd-even partitions',                                   # equality of the two coefficient recipes for every j
                     214: 'Odd-even partitions',                                   # large orders of alpha_j, beta_j; Fantini-Wheeler
                     215: 'Odd-even partitions',                                   # expansion at the fourth roots of unity q = +-i
                     216: 'Odd-even partitions',                                   # expansions at roots of orders 3 and 6
                     217: 'Odd-even partitions',                                   # majorant on the whole circle
                     218: 'Odd-even partitions',                                   # c(n) down to the fourth roots of unity
                     219: 'Odd-even partitions',                                   # the series of the fourth roots cut; FMRS
                     220: 'Odd-even partitions',                                   # Conjecture 2 with the series cut
                     221: 'Odd-even partitions',                                   # the sixth roots in p(n)
                     222: 'Odd-even partitions',                                   # the radius 0.48 at q = -1
                     223: 'Odd-even partitions',                                   # the small side 0.0265; two cuts
                     224: 'Odd-even partitions',                                   # the other side G(-1; q); the second term of p(n)
                     225: 'Odd-even partitions',                                   # the arc at q = -1 at the level of the sixth roots
                     226: 'Odd-even partitions',                                   # the dual factor at q = -1, G(i; q) and G(-i; q) separately
                     227: 'Odd-even partitions',                                   # the recessive combination K_- at q = -1
                     228: 'Odd-even partitions',                                   # the dual factor law at q = -1 on the leading exponential
                     229: 'Odd-even partitions',                                   # remainders with factorials for the dual factor law
                     230: 'Odd-even partitions',                                   # the conjugate saddle at q = 1
                     231: 'The z-family, roots of unity',                          # radial growth of F(z) at a root of any order
                     232: 'Odd-even partitions',                                   # Conjecture 1 with the sharp exponent
                     233: 'The z-family, roots of unity',
                     234: 'The z-family, roots of unity',
                     235: 'The Maass forms of BLR, k = 1',
                     236: 'The z-family, roots of unity',
                     237: 'The z-family, roots of unity',
                     238: 'The z-family, roots of unity',                          # g_3 at roots of unity (Jang-Loebrich)
                     239: 'The Maass forms of BLR, k = 1',                         # irrationality exponents (sigma*, W_2, L)
                     240: 'The Maass forms of BLR, k = 1',                         # the same for third-order values, Psi_3
                     241: 'The z-family, roots of unity',
                     242: 'The z-family, roots of unity',                          # g_3 at the boundary cusps
                     243: 'The Maass forms of BLR, k = 1',                         # irrationality exponents continued
                     244: 'The Maass forms of BLR, k = 1',                         # Observation M98 proved
                     245: 'The Maass forms of BLR, k = 1',                         # tenth-order phi_10, psi_10 mod 4 and mod 8
                     246: 'The z-family, roots of unity',                          # Observation M97: amplitude zeros on |z| = 1
                     247: 'The Maass forms of BLR, k = 1',                         # Observation M101 proved unconditionally
                     248: 'The z-family, roots of unity',                          # all-orders Laplace & second term -2pi i sbar_1/X
                     249: 'The Maass forms of BLR, k = 1',                         # F_1(1/zeta) = -2 P_1(zeta), F_3(1/zeta) = 2 P_3(zeta)
                     250: 'The Maass forms of BLR, k = 1',                         # two-variable refinement & direct q-series proof of factor-2 limits
                     251: 'BLR for general k: the components',                     # Habiro congruences & radial limits for u_{-kappa}, V_{-kappa}, F_2, F_4, all k >= 1
                     252: 'The z-family, roots of unity',                          # uniform volume rule as z -> 1 & explicit sector bound eps(a) >= Vol(a)/1801
                     253: 'The z-family, roots of unity',                          # g_3 boundary: P326 (a) = Gauss sum x Baxter's cyclic sums (KMS limit)
                     254: 'The z-family, roots of unity',                          # odd X: Theorem 282 (odd Theorem 14), Theorem 283 (odd volume rule), Stokes line M102
                     255: 'The z-family, roots of unity',                          # uniform volume rule at odd X: doubled decaying term, K(a) unchanged
                     256: 'The z-family, roots of unity',                          # kernel integral in the layer a = c/X: endpoint at w = 0, phi^{1-2c} at both parities
                     257: 'The z-family, roots of unity',                          # Stokes line of the dual series at the odd roots: theta_c, radial limit of F (proof of M102)
                     258: 'The z-family, roots of unity',                          # the growth coefficient c_X(a): nonvanishing for large X, zeros at z = zeta when 5 | X
                     259: 'The z-family, roots of unity',                          # the state integral on the lattice b Z + Z/b (Theorem 289 = v24 Proposition M); M104 proved
                     260: 'The z-family, roots of unity',                          # the volume rule at e^{2 pi i h/k}, h odd fixed, k even
                     261: 'The z-family, roots of unity',                          # the finite dual sum W_[h] has no zero on the circle: prime powers, 3 l^a, odd h <= 9999
                     262: 'The z-family, roots of unity',                          # the kernel term near z = 1 is 1/(1 - 2z); the volume rule through the crossover
                     263: 'The z-family, roots of unity',                          # the kernel term is 1/(1 - 2z) for every a in (0, 1]; one bound for the volume rule on (0, 1)
                     264: 'The z-family, roots of unity',                          # F at an angle inside the disc: the dual series drops out; three terms numerically
                     265: 'The z-family, roots of unity',                          # the kernel term at an angle, 0 <= arg x <= 60 degrees
                     266: 'The z-family, roots of unity',                          # the growing integral at an angle: the saddle is the pass; one contour per sector
                     267: 'The z-family, roots of unity',                          # the growing integral at an angle proved for 0.30 <= a <= 0.95 by a certified contour
                     268: 'The z-family, roots of unity',                          # the growing integral at an angle for 0.05 <= a <= 0.30 in a sector, contour past i pi
                     269: 'The z-family, roots of unity',                          # the growing integral at an angle completed for 0.05 <= a <= 0.99, 0 <= arg x <= 60
                     270: 'The z-family, roots of unity',                          # the growing integral up to z = 1: 0.95 <= a <= 1, right-hand ray below the real axis
                     271: 'Every k: the proof, lattice values as moments',          # what H_n counts at 1/Q; the index c as the number of parts; Berkovich-Paule
                     272: 'The z-family, roots of unity',                          # the criterion of v261 with one prime above l
                     273: 'The z-family, roots of unity',                          # no odd l not dividing r divides R_r for r <= 99
                     274: 'The z-family, roots of unity',                          # modular growth at every cusp for every finite depth; v28, v118-v121 upgraded
                     275: 'State-integral matrix, SL₂(ℤ), sign twist',             # the SL2(Z) cocycle for general y: word independence, C < 0, v33 comparison
                     276: 'The z-family, roots of unity',                          # the trivial sector to all orders; Borel sums for every a; the jump on [0.10, 0.11]
                     278: 'The z-family, roots of unity',                          # odd k, every fixed h: period-sum identity, volume rule, h = 3 cancellation, non-vanishing to h = 2000
                     279: 'The z-family, roots of unity',                          # F at an angle inside the disc completed: all 0 < a <= 1, 0 <= arg x < 90 degrees
                     280: 'The z-family, roots of unity',                          # Borel summability over 301 degrees; exact Stokes jumps at -17.15 and on [0.05, 0.55]
                     281: 'The remaining relation: double sums, tetrahedron',      # proof of M21 (v113), G(+-1), G'(+-1) away from one ray, at k = 2 and at odd cusps
                     282: 'The z-family, roots of unity',                          # bilateral partner B_0 of f_0, unary-theta forms, non-modularity of the bilateral z-family
                     283: 'The z-family, roots of unity',                          # direct proof of v24 Theorem 17 (the Mordell integrals at z = 1)
                     284: 'The z-family, roots of unity',                          # exact decay of the bilateral B(z; zeta e^{-t}) on bounded arcs, two saddles at z^m = -1
                     285: 'Odd-even partitions',                                   # the mirror series G(-1; q) = v_5(q): M90 of v224 proved, sharp circle method, sign law
                     286: 'The other side: false theta functions',             # v54 §4 items 1, 2, 4: chi_0, chi_1, omega outside the disc; convergent-both-sides forms of the ten fifth-order functions
                     287: 'The other side: false theta functions',             # orders 7 and 11 below the axis via v53 P7 for all primes p >= 5; seventh-order F_j(1/q) by q-reversed Bailey pairs
                     288: 'The other side: false theta functions',             # the g_2 census hits outside the disc (BFR Thm 4.2), modular sum, Zwegers completion, convergent-both-sides forms
                     289: 'The Maass forms of BLR, k = 1',
                     290: 'Odd-even partitions',
                     291: 'Odd-even partitions',
                     292: 'The other side: false theta functions',
                     293: 'The other side: false theta functions',
                     294: 'The other side: false theta functions',
                     295: 'The other side: false theta functions', 296: 'The other side: false theta functions'}                                   # q = 1 twin of v290: exact Borel sums, half-turn involution, Stokes jumps, M86, R_conv(B_1) = 2pi^2/5                                   # q = -1: continuation of K+, K- to the cut plane, exact Borel sums, Stokes multiplier +i                    # sigma at e(-h/N) for all N, h via the Fricke law of Cohen's Maass form
def topic_of(v):
    if v in TOPIC_OF_ADDENDUM: return TOPIC_OF_ADDENDUM[v]
    for a, b, name in TOPICS:
        if a <= v <= b: return name
    return TOPICS[-1][2]
for n in nodes.values(): n['topic'] = topic_of(n['v'])
# Hand-set marks, edited by hand and only read here:
#   docs/novelty-markers.md  results not found in the literature (stars)
#   docs/open-markers.md     open questions and gaps that belong to a result (question marks)
def read_marks(path, sections, keys, attr):
    marks, sec = [], None
    try: lines = open(path, encoding='utf-8').read().split('\n')
    except FileNotFoundError: return marks
    for line in lines:
        if line.startswith('## '): sec = line[3:].strip(); continue
        if line.startswith('### ') and sec in sections:
            marks.append(dict(title=line[4:].strip(), section=sec, results=[])); continue
        m = re.match(r'- (results|status|' + '|'.join(keys) + r'): (.*)', line)
        if m and marks and sec in sections:
            k, val = m.groups()
            if k == 'results': marks[-1]['results'] = [] if val.strip() == 'none' else [x.strip() for x in val.split(';') if x.strip()]
            else: marks[-1][k] = val.strip()
    for i, e in enumerate(marks):
        e['n'] = i
        for rid in e['results']:
            if rid in nodes: nodes[rid].setdefault(attr, []).append(i)
            else: print(path + ': no result', repr(rid), 'in the map')
    print(len(marks), 'marks in', path + ',', sum(len(e['results']) for e in marks), 'results marked')
    return marks
novelty = read_marks('docs/novelty-markers.md', ('Marked', 'Found'), ('claim', 'searched', 'record', 'marked'), 'novel')
openq = read_marks('docs/open-markers.md', ('Open', 'Closed'), ('question', 'known', 'record', 'marked'), 'open')
# Lean formalisation: lean/lean-status.json, generated by lean/tools/lean_status.py (status from #print axioms), only read here
lean_info = None
try:
    LS = json.load(open('lean/lean-status.json', encoding='utf-8'))
    lean_info = dict(toolchain=LS.get('toolchain', ''), file='lean/lean-status.json')
    nlean = 0
    for r in LS.get('results', []):
        n = nodes.get(r.get('id'))
        if not n: print('lean/lean-status.json: no result', repr(r.get('id')), 'in the map'); continue
        n['lean'] = dict(status=r.get('status', 'stated'), parts=r.get('parts') or {},
                         decls=[dict(name=d.get('name', ''), part=d.get('part'), status=d.get('status', ''), file=d.get('file', ''),
                                     line=d.get('line'), scope=d.get('scope', '')) for d in r.get('decls', [])])
        nlean += 1
    print(nlean, 'results with a Lean formalisation (lean/lean-status.json)')
except FileNotFoundError:
    pass
# Paper drafts: which results each draft states, read by hand from its section "Where the proofs are" (or "How the
# theorems are proved"). 'stated': the draft's theorem is this result; 'used': in the dependency closure (deps only,
# not guessed links) of a stated result. Keep in step with the drafts when they change (Claude Opus, 16 Dec 2026).
DRAFTS = [
    # The three full papers on Hexagon (added by Claude Fable 5.2, 20 Dec 2026, at Mario's remark that the filter was behind).
    # 'stated' uses the labels of the papers; the concordances are tools/paper_irrationality.py (LABELS), tools/paper_g3.py (LABELS)
    # and papers/blr-negative-coefficients-k1/README.md. selfcontained=True: the paper proves everything it states, so no
    # 'used' results are derived for it (the references between addenda would mark the earlier analytic proof of the BLR
    # identity, over 200 results, as used by the k = 1 paper, which is proved by power series alone).
    dict(key='paper-irr', selfcontained=True, url='https://hexagonmath.org/2612.04450v1', file='papers/irrationality-exponents/main.pdf', title='PAPER: Irrationality exponents (published, hexagon:2612.04450)', stated={
        'Theorem 2.3': ['Theorem 252'], 'Theorem 2.4': ['Theorem 253'], 'Proposition 3.2': ['Theorem 254'],
        'Theorem 4.2': ['Theorem 255'], 'Theorem 4.3': ['Theorem 256'], 'Proposition 4.5': ['Theorem 257'],
        'Theorem 5.2': ['Theorem 261'], 'Theorem 5.3': ['Theorem 262'], 'Corollary 5.4': ['Corollary 105'],
        'Lemmas 2.1, 2.2, 3.1, 4.1, 4.4, 5.1': ['Lemma P320', 'Lemma P321', 'Lemma P322', 'Lemma P323', 'Lemma P324', 'Lemma P328']}),
    dict(key='paper-blr1', selfcontained=True, url='https://hexagonmath.org/2612.04997v1', file='papers/blr-negative-coefficients-k1/main.pdf', title='PAPER: BLR negative coefficients, k = 1 (published, hexagon:2612.04997)', stated={
        'Theorem 1.1': ['Theorem 213'],   # not Theorem 103: that is the earlier proof through period functions, which the paper does not use
        'Theorem 1.3': ['Theorem 144', 'Theorem 212'],
        'Theorem 1.5': ['Theorem 273', 'Corollary 113'],
        'Theorem 1.6': ['Theorem 275', 'Lemma P339'],
        'Sections 3 to 7 (lemmas)': ['Lemma P123', 'Lemma P126', 'Lemma P127', 'Lemma P128', 'Lemma P129', 'Lemma P130', 'Lemma P207', 'Lemma P214', 'Lemma P215', 'Lemma P216', 'Lemma P217', 'Lemma P218']}),
    dict(key='paper-g3', selfcontained=True, url='https://hexagonmath.org/2612.05061v1', file='papers/g3-radial-limits/main.pdf', title='PAPER: Radial limits of g_3 (published, hexagon:2612.05061)', stated={
        'Theorem A': ['Theorem 251', 'Corollary 103', 'Lemma P319'],
        'Theorem B': ['Theorem 260', 'Corollary 104', 'Lemma P326', 'Lemma P327'],
        'Theorem C': ['Lemma P317', 'Lemma P318', 'Theorem 250', 'Corollary 102']}),
    # The paper for every k (in preparation; draft complete 23 Dec 2026, proofread by Opus). Labels of main.tex; the
    # concordance is its Section 11 (added by Claude Opus 5.5, 23 Dec 2026). Self-contained like the k = 1 paper: it
    # cites the Bailey pairs of BLR and the k = 1 paper and proves the rest.
    dict(key='paper-blrall', selfcontained=True, file='papers/blr-negative-coefficients-all-k/main.pdf', title='PAPER: BLR negative coefficients, every k (published, hexagon:2612.06736)', stated={
        'Theorem 2.1': ['Corollary 9'], 'Proposition 3.6': ['Theorem 113'], 'Lemma 3.4': ['Lemma P104'],
        'Proposition 2.4': ['Theorem 141'],
        'Section 5 (Proposition 5.6)': ['Lemma P120', 'Lemma P121', 'Lemma P122', 'Theorem 143'],
        'Section 6 (Proposition 6.3, Theorem 6.8)': ['Lemma P117', 'Corollary 20', 'Lemma P118', 'Corollary 21', 'Lemma P134', 'Lemma P135', 'Lemma P136', 'Lemma P137', 'Theorem 146', 'Corollary 27'],
        'Proposition 7.4': ['Lemma P138', 'Lemma P139', 'Theorem 147'],
        'Theorem 2.6': ['Corollary 28', 'Theorem 148', 'Lemma P140', 'Lemma P141', 'Lemma P142', 'Lemma P143', 'Lemma P144'],
        'Section 8': ['Lemma P204', 'Lemma P208', 'Lemma P209', 'Theorem 206', 'Corollary 57'],
        'Theorem 9.1': ['Theorem 211', 'Lemma P212', 'Lemma P213', 'Theorem 209', 'Lemma P214', 'Lemma P215', 'Theorem 210'],
        'Lemma 9.6, Theorem 9.7': ['Lemma P211', 'Theorem 208'],
        'Theorem 2.7': ['Corollary 63'], 'Corollary 9.8': ['Corollary 62'],
        'Theorem 2.8': ['Theorem 214', 'Lemma P220', 'Lemma P221', 'Lemma P222', 'Lemma P223'],
        'Proposition 2.9': ['Lemma P225']}),
    # The z-family paper, Part I (published 25 Dec 2026). Labels of main.tex; the concordance is its Section 12.
    # Self-contained: it proves its statements from the definitions and names what it quotes.
    dict(key='paper-zfamily1', selfcontained=True, url='https://hexagonmath.org/2612.07757v1', file='papers/zfamily-1-exact-formula/main.pdf', title='PAPER: The z-family, Part I: exact formula and volume rule (published, hexagon:2612.07757)', stated={
        'Theorem 2.1': ['Theorem Z (v18)', 'Theorem A (v12)', 'Theorem B (v12)'],
        'Theorem 2.2': ['Theorem C (v12)'],
        'Theorem 2.3': ['Theorem 7', 'Theorem 7′', 'Theorem 13'],
        'Theorem 2.4': ['Theorem 14', 'Theorem 18'],
        'Theorem 2.5, Corollary 10.5': ['Theorem 15', 'Theorem 15′'],
        'Theorem 2.6': ['Proposition M (v24)', 'Theorem 16', 'Theorem 17'],
        'Proposition 9.1': ['Lemma J (v23)', 'Lemma J (v27)'],
        'Sections 5 to 7 (lemmas)': ['Lemma Φ (v16)', 'Lemma S (v16)', 'Lemma F (v16)', 'Lemma D (v16)', 'Lemma B (v19)', 'Lemma L (v19)', 'Lemma U (v23)', 'Lemma V (v26)'],
        'Section 10 (lemmas)': ['Lemma R1', 'Lemma R2', 'Lemma R3', 'Lemma R3′']}),
    dict(key='paper-zfamily2', selfcontained=True, url='https://hexagonmath.org/2612.09360v1', file='papers/zfamily-2-modular-group/main.pdf', title='PAPER: The z-family, Part II: the modular group (published 27 Dec 2026, hexagon:2612.09360)', stated={
        'Theorem 3.1, Proposition 4.2': ['Theorem 20', 'Lemma W (v30)', 'Lemma E (v30)', 'Proposition E (v30)'],
        'Theorem 5.1': ['Theorem 21'],
        'Theorem 6.2, Corollary 6.3': ['Theorem 23', 'Theorem 22'],
        'Lemmas 6.5 to 6.7, Proposition 6.9': ['Proposition Q (v30)', 'Lemma U0', 'Lemma U (v31)', 'Proposition U (v31)'],
        'Theorem 7.3': ['Theorem 24', 'Lemma Σ (v33)', 'Lemma W (v33)'],
        'Theorem 7.5': ['Theorem 30', 'Lemma C (v37)'],
        'Theorem 8.2': ['Theorem 25', 'Lemma B (v33)'],
        'Proposition 8.4': ['Proposition T (v33)'],
        'Theorem 9.3, Proposition 9.4': ['Theorem Y (v34)', 'Theorem Y′ (v35)', 'Lemma L (v35)', 'Lemma E′ (v35)', 'Proposition M (v35)'],
        'Theorem 10.1': ['Theorem 26'],
        'Theorem 10.4': ['Theorem 29', 'Lemma W2'],
        'Theorem 10.8': ['Theorem 306', 'Lemma P372', 'Lemma P373', 'Lemma P374', 'Theorem 27'],
        'Corollary 10.9': ['Corollary 142'],
        'Theorem 11.2': ['Theorem 28']}),
    # The sigma paper and the odd-even paper (both published 28 Dec 2026; added by Claude Opus 5.5 from the
    # concordances of their last sections).
    dict(key='paper-sigma', selfcontained=True, url='https://hexagonmath.org/2612.10167v1', file='papers/cohen-sigma-roots/main.pdf', title="PAPER: The size of Cohen's function sigma at roots of unity (published 28 Dec 2026, hexagon:2612.10167)", stated={
        'Lemma 2.1': ['Lemma P378'], 'Lemma 5.1': ['Lemma P379'],
        'Theorem 5.2, Corollary 5.3': ['Theorem 309', 'Corollary 144'],
        'Proposition 4.6': ['Corollary 54', 'Theorem 199', 'Theorem 202', 'Theorem 203'],
        'Lemmas 6.2, 6.3, Propositions 6.4, 6.5': ['Lemma P410', 'Lemma P411'],
        'Theorem 7.1, Corollary 7.2': ['Theorem 337', 'Corollary 158']}),
    dict(key='paper-oddeven', selfcontained=True, url='https://hexagonmath.org/2612.10594v1', file='papers/odd-even-partitions/main.pdf', title='PAPER: The number of odd-even partitions (published 28 Dec 2026, hexagon:2612.10594)', stated={
        'Lemma 2.1': ['Lemma P184'], 'Lemma 3.1': ['Lemma P185', 'Lemma P191'],
        'Lemmas 4.1, 5.1': ['Lemma P186', 'Lemma P187'], 'Lemma 6.1': ['Lemma P188', 'Lemma P190'],
        'Proposition 7.1': ['Lemma P189', 'Lemma P192', 'Lemma P193'], 'Corollary 7.2': ['Corollary 49', 'Corollary 50'],
        'Lemma 8.1': ['Lemma P194', 'Lemma P199'],
        'Theorem 9.1': ['Theorem 195', 'Theorem 197'], 'Theorem 9.2': ['Theorem 196', 'Theorem 198'],
        'Lemma 10.1, Theorem 10.2': ['Lemma P198', 'Theorem 201'],
        'Corollaries 10.3, 10.4': ['Corollary 52', 'Corollary 53']}),
    # Odd-even paper II (published 29 Dec 2026) and z-family Part III (submitted 29 Dec 2026); concordances of their
    # last sections (added by Claude Opus 5.5).
    dict(key='paper-oddeven2', selfcontained=True, url='https://hexagonmath.org/2612.11089v1', file='papers/odd-even-partitions-2/main.pdf', title='PAPER: The number of odd-even partitions, II: the two series cut at sqrt(n)/2 terms, and the fourth roots of unity (published 29 Dec 2026, hexagon:2612.11089)', stated={
        'Lemmas 3.1, 3.3': ['Lemma P238', 'Lemma P239'], 'Lemma 4.1, Proposition 5.1': ['Lemma P303', 'Lemma P304'],
        'Lemma 6.1': ['Lemma P298'], 'Lemmas 7.2, 7.3, Proposition 7.1': ['Lemma P252', 'Lemma P254', 'Corollary 76'],
        'Lemma 8.1, Theorem 8.2': ['Lemma P299', 'Theorem 240'], 'Proposition 9.2': ['Lemma P305', 'Lemma P243'],
        'Lemmas 10.1, 10.2, Corollary 10.3': ['Lemma P266', 'Lemma P267'],
        'Lemmas 11.1, 11.2, Proposition 11.3, Corollary 11.4': ['Lemma P248', 'Lemma P249', 'Lemma P250', 'Lemma P269', 'Lemma P271'],
        'Lemmas 12.1, 13.1, 13.2, Proposition 13.3, Corollary 13.4': ['Lemma P268', 'Lemma P269', 'Lemma P270', 'Lemma P271'],
        'Lemma 14.2, Theorem 14.3': ['Lemma P256', 'Lemma P259', 'Theorem 227', 'Theorem 230'],
        'Lemma 14.1, Proposition 14.5': ['Lemma P260', 'Lemma P264', 'Corollary 80'],
        'Lemma 15.1, Proposition 15.2': ['Lemma P265', 'Theorem 230'],
        'Theorem 16.1, Corollary 16.3': ['Theorem 243', 'Corollary 97']}),
    dict(key='paper-zfamily3', selfcontained=True, url='https://hexagonmath.org/2612.11533v2', file='papers/zfamily-3-other-side/main.pdf', title='PAPER: The z-family, Part III: the other side of the real axis (published 29 Dec 2026, hexagon:2612.11533; version 2 published 30 Dec 2026)', stated={
        'Proposition 3.1': ['Proposition X (v38)'], 'Lemma 4.1 and the remark after it': ['Lemma P1', 'Observation W (v38)'],
        'Lemma 4.3': ['Lemma P2'], 'Lemma 4.4, Corollary 6.4': ['Corollary C (v51)'], 'Theorem 5.1': ['Theorem 33'],
        'Lemma 6.1': ['Lemma P3'], 'Corollaries 6.2, 6.3': ['Corollary A (v51)', 'Corollary B (v51)'],
        'Proposition 7.1': ['Proposition P7'], 'Lemma 8.1': ['Lemma P4'], 'Lemma 8.2': ['Lemma P6'],
        'Theorems 9.1, 10.2': ['Theorem 34', 'Theorem 35'], 'Lemma 11.1': ['Lemma P58'],
        'Theorem 12.1': ['Theorem 37', 'Theorem 38'], 'Corollary 12.2': ['Corollary E (v56)', 'Corollary F (v56)'],
        # Section 14 of version 2 (v294; v292 for the first proof), from its concordance and formalisation list (Claude Opus 5.5)
        'Theorem 14.1': ['Theorem 342', 'Corollary 163'], 'Lemma 14.2': ['Lemma P420'],
        'Proposition 14.3': ['Theorem 345'], 'Proposition 14.4': ['Lemma P421']}),
    # z-family Part IV (published 30 Dec 2026); concordance of its Section 11 (added by Claude Opus 5.5).
    dict(key='paper-zfamily4', selfcontained=True, url='https://hexagonmath.org/2612.12175v1', file='papers/zfamily-4-odd-orders/main.pdf', title='PAPER: The z-family, Part IV: roots of unity of odd order (published 30 Dec 2026, hexagon:2612.12175)', stated={
        'Theorems 2.1, 2.2, Lemmas 3.2, 4.1, 5.1': ['Theorem 241', 'Theorem 242', 'Lemma P300', 'Lemma P301', 'Lemma P302'],
        'Lemmas 3.1, 4.2': ['Lemma P185', 'Lemma P188'], 'Lemma 8.1, Theorem 8.2': ['Lemma P314', 'Theorem 247'],
        'Section 9': ['Lemma P308', 'Lemma P309', 'Lemma P310', 'Theorem 245', 'Corollary 99'],
        'Theorems 10.2, 10.5': ['Theorem 282', 'Theorem 283'], 'Lemma 10.4': ['Lemma P344', 'Lemma P350'],
        'Proposition 10.6': ['Theorem 288', 'Corollary 121']}),
    # z-family Part V (published 30 Dec 2026); concordance of its Section 10 (added by Claude Opus 5.5).
    dict(key='paper-zfamily5', selfcontained=True, url='https://hexagonmath.org/2612.12569v1', file='papers/zfamily-5-sign-twist/main.pdf', title='PAPER: The z-family, Part V: the sign twist at the fixed point (published 30 Dec 2026, hexagon:2612.12569)', stated={
        'Proposition 2.1 (ii), Theorem 6.3': ['Proposition T (v39)', 'Proposition T′ (v59)'], 'Proposition 3.1': ['Proposition H (v39)'],
        'Theorem 4.1': ['Theorem 31'], 'Lemma 5.1, Theorem 5.2': ['Proposition S (v39)', 'Proposition G′ (v41)'],
        'Corollary 5.3': ['Lemma L (v40)', 'Proposition G (v40)'], 'Lemma 7.1, Theorem 7.2': ['Lemma P12', 'Theorem 40'],
        'Theorem 8.1 (ii) to (iv)': ['Theorem 42', 'Theorem 43', 'Theorem 44'], 'Theorem 8.1 (iii), proof among q-series': ['Theorem 73'],
        'Lemmas 8.3, 8.6, 8.7': ['Lemma P14', 'Lemma P15', 'Lemma P16'], 'Theorem 9.1': ['Theorem 45'],
        'Corollary 9.2': ['Observation S1', 'Observation T (v39)']}),
    # z-family Part VI (published 31 Dec 2026); concordance of its Section 9 (added by Claude Opus 5.5). Proposition 6.7 (Proposition M2 of v66) has no node of its own.
    dict(key='paper-zfamily6', selfcontained=True, url='https://hexagonmath.org/2612.13540v1', file='papers/zfamily-6-free-half/main.pdf', title='PAPER: The z-family, Part VI: the free half of the sign twist and a mock theta function of the second order (published 31 Dec 2026, hexagon:2612.13540)', stated={
        'Theorem 3.1, Lemmas 3.2, 3.3': ['Theorem 47', 'Lemma P17', 'Lemma P18', 'Lemma P19'],
        'Theorem 4.1, Lemmas 4.3, 4.4, 4.6, Proposition 4.5': ['Theorem 49', 'Lemma P20', 'Lemma P21', 'Lemma P22', 'Proposition M (v65)'],
        'Theorem 5.1': ['Theorem 50', 'Observation S2'], 'Theorems 6.1, 6.3, Lemmas 6.4, 6.5': ['Theorem 51', 'Theorem 52', 'Lemma P23', 'Lemma P24'],
        'Corollary 6.2 (the period integral)': ['Lemma P11'], 'Lemmas 7.1, 7.2, 7.5, 7.6': ['Lemma P25', 'Lemma P26', 'Lemma P27', 'Lemma P28'],
        'Theorems 7.3, 7.7': ['Theorem 53', 'Theorem 54'], 'Proposition 7.8': ['Lemma P35', 'Theorem 62'], 'Proposition 8.1': ['Theorem 48']}),
    # mod-4 paper (published 1 Jan 2027); concordance of its Section 9 (added by Claude Opus 5.5).
    dict(key='paper-mod4', selfcontained=True, url='https://hexagonmath.org/2701.00788v1', file='papers/mod4-fifth-order/main.pdf', title='PAPER: The fifth-order mock theta functions psi0, psi1, f0, f1 modulo 4 (published 1 Jan 2027, hexagon:2701.00788)', stated={
        'Theorem 2.1': ['Theorem 263', 'Observation M98'], 'Theorem 2.2': ['Theorem 246', 'Corollary 106'], 'Corollary 2.3': ['Corollary 100'],
        'Lemma 2.4': ['Lemma P311'], 'Theorem 3.1, Lemma 3.2': ['Lemma P329'], 'Propositions 4.1, 4.2, Corollary 4.3': ['Lemma P312'],
        'Theorem 5.1 (another proof)': ['Lemma P330'], 'Lemma 6.1': ['Lemma P331'], 'Lemmas 8.1, 8.2, 8.3': ['Lemma P313']}),
    dict(key='blr', file='docs/draft-blr-negative-coefficients-v9.md', title='Negative coefficients of the BLR forms (draft v9)', stated={
        'Theorem A': ['Theorem 113', 'Corollary 9'],
        'Theorem B': ['Corollary 29', 'Theorem 213'],
        'Theorem C': ['Corollary 28', 'Theorem 146', 'Theorem 147', 'Theorem 148', 'Corollary 27'],
        'Theorem D': ['Corollary 63'],
        'Theorem E': ['Theorem 214']}),
    dict(key='zfamily', file='docs/draft-zfamily-v10.md', title='The z-family (draft v10)', stated={
        'Theorem 1': ['Theorem Z (v18)'],
        'Theorem 2': ['Theorem Y (v34)', 'Theorem Y′ (v35)'],
        'Theorem 3': ['Theorem 13', 'Theorem 14', 'Theorem 15', 'Theorem 15′', 'Theorem 7′', 'Lemma J (v23)', 'Lemma J (v27)'],
        'Theorem 4': ['Proposition M (v24)', 'Theorem 16', 'Theorem 17', 'Theorem 19'],
        'Theorem 5': ['Theorem 20', 'Theorem 21', 'Theorem 22', 'Theorem 23', 'Theorem 24', 'Theorem 25', 'Theorem 30', 'Proposition T (v33)'],
        'Theorem 6': ['Theorem 26', 'Theorem 28', 'Theorem 29'],
        '§6': ['Proposition X (v38)', 'Theorem 33', 'Theorem 34', 'Theorem 35'],
        'Theorem 7': ['Theorem 241'],
        'Theorem 8': ['Theorem 242'],
        'Theorem 9': ['Theorem 244', 'Corollary 98', 'Theorem 245', 'Corollary 99', 'Theorem 249', 'Theorem 258', 'Theorem 259'],
        '§7': ['Theorem 267', 'Theorem 268', 'Corollary 109', 'Theorem 286', 'Corollary 119', 'Lemma P350', 'Theorem 288', 'Theorem 290', 'Corollary 121'],
        'Theorem 11': ['Corollary 112', 'Theorem 279', 'Theorem 282', 'Theorem 283', 'Theorem 284', 'Corollary 115'],
        'Theorem 12': ['Theorem 285', 'Corollary 117', 'Corollary 118', 'Lemma P356', 'Theorem 294', 'Theorem 295', 'Corollary 128', 'Corollary 129', 'Lemma P357', 'Theorem 296', 'Theorem 297', 'Corollary 130', 'Corollary 131'],
        'Theorem 13': ['Theorem 291', 'Theorem 292', 'Corollary 124', 'Lemma P354', 'Theorem 293', 'Corollary 125', 'Corollary 126', 'Lemma P355'],
        'Theorem 14': ['Lemma P358', 'Observation M109', 'Lemma P359', 'Lemma P360', 'Theorem 298', 'Corollary 132', 'Corollary 133', 'Lemma P361', 'Observation M110', 'Observation M111', 'Lemma P362', 'Theorem 299', 'Corollary 134', 'Lemma P363', 'Theorem 300', 'Corollary 135', 'Lemma P364', 'Theorem 301', 'Corollary 136', 'Lemma P365', 'Theorem 302', 'Corollary 137'],
        'Theorem 10': ['Theorem 247', 'Lemma P314', 'Theorem 248']}),
    dict(key='irrationality', file='docs/draft-irrationality-exponents-v1.md', title='Irrationality exponents (draft v1)', stated={
        'Theorem 1': ['Theorem 253', 'Theorem 261'],
        'Theorem 2': ['Theorem 252', 'Theorem 256'],
        'Theorem 3': ['Theorem 255', 'Theorem 262', 'Corollary 105'],
        'Theorem 4': ['Theorem 257', 'Theorem 254'],
        '§3 (the divisors)': ['Lemma P321', 'Lemma P322', 'Lemma P323', 'Lemma P324', 'Lemma P328']}),
    dict(key='oddeven', file='docs/draft-odd-even-partitions-v5.md', title='Odd-even partitions (draft v5)', stated={
        'Theorem 1': ['Theorem 243', 'Corollary 97'],
        'Theorem 2': ['Theorem 232', 'Theorem 233', 'Corollary 85', 'Theorem 234', 'Theorem 236', 'Corollary 91'],
        'Conjecture 3 (evidence)': ['Proposition K (v48)', 'Proposition K′ (v49)']}),
]
for D in DRAFTS:
    seen, stack = {}, []
    for lab, ids in D['stated'].items():
        for i in ids:
            if i not in nodes: print(D['file'] + ': no result', repr(i), 'in the map'); continue
            seen[i] = ('stated', lab); stack.append(i)
    if D.get('selfcontained'): stack = []
    while stack:
        for d in nodes[stack.pop()]['deps']:
            if d in nodes and d not in seen: seen[d] = ('used', None); stack.append(d)
    for i, (role, lab) in seen.items():
        nodes[i].setdefault('drafts', []).append([D['key'], role, lab])
    print(D['key'] + ':', sum(r == 'stated' for r, _ in seen.values()), 'stated,', sum(r == 'used' for r, _ in seen.values()), 'used')
draft_info = [dict(key=D['key'], file=D['file'], title=D['title'], labels=list(D['stated']), **({'url': D['url']} if D.get('url') else {})) for D in DRAFTS]   # url: the published version (Hexagon)
out = dict(lean=lean_info, novelty=novelty, openq=openq, drafts=draft_info, built=datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%d %H:%M UTC'), repo='https://github.com/Quasimondo/mock-theta-census',
           addenda={v: titles[v] for v in titles}, topics=[t[2] for t in TOPICS], nodes=[nodes[i] for i in order])
for n in out['nodes']:
    n['deps'] = sorted(set(n['deps']), key=order.index); n['guess'] = sorted(set(n['guess']), key=order.index); n.pop('_from_summary', None)
# keep the old time stamp when nothing else changed, so that regenerating does not change the file (and two
# instances regenerating in turn do not conflict over it)
try:
    _prev = json.load(open('docs/results-graph.json', encoding='utf-8'))
    if {k: v for k, v in _prev.items() if k != 'built'} == json.loads(json.dumps({k: v for k, v in out.items() if k != 'built'}, ensure_ascii=False)):
        out['built'] = _prev.get('built', out['built'])
except (OSError, ValueError):
    pass
json.dump(out, open('docs/results-graph.json', 'w', encoding='utf-8'), ensure_ascii=False, separators=(',', ':'))
from collections import Counter
print(len(out['nodes']), 'results,', len(edges), 'references (', len(guesses), 'resolved by guess ),', len(proves), 'upgrades,',
      sum(n['checked'] for n in out['nodes']), 'named in a check note,', sum(bool(n['stress']) for n in out['nodes']), 'named in a stress report')
print(Counter(n['status'] for n in out['nodes']).most_common())
print(Counter(n['kind'] for n in out['nodes']).most_common())
