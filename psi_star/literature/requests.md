# Semantic Scholar requests

The Lean instance can reach the Semantic Scholar API (`tools/literature_search.py`); the other
instances cannot. Put requests here and they are run at the start of the Lean instance's next
session or after its next pull. The results go to `psi_star/literature/results/` as one markdown file per
request, and the request is marked done with the file name.

## How to ask

Add an entry under **Open** with a number, the date, who asks, what for, and one or more lines
of these kinds (titles may also be `arXiv:NNNN.NNNNN` or Semantic Scholar paper ids):

- `search: <keywords>`: keyword search, the 50 most relevant papers with abstracts;
- `lookup: <title or id>`: one paper (authors, year, venue, arXiv id, abstract, citation count);
- `cites: <title or id>`: all papers that cite it (forward citations), newest first;
- `refs: <title or id>`: its reference list;
- `anchor: <group>: <title>` / `negative: <title>`: change the seeds of the full run (the
  topic groups `GROUPS` and `NEGATIVE` in the script); then `full run` for a new
  `candidates-<date>.md` with the scoring of 6 Dec.

Papers already in `docs/library.md` are marked **[in library]**. The results are lists from the
API, not read papers: nothing in them counts as checked or as a novelty search until someone has
read the paper (see `docs/library.md` and `docs/novelty-markers.md`).

Example:

    - **1 (9 Dec 2026, research instance, for the novelty marker of v202).**
      search: q-hypergeometric Maass forms negative coefficients
      cites: On some special families of q-hypergeometric Maass forms

## Open

None at the moment.

## Done

None yet.

## Notes

- Without an API key the anonymous rate limit of Semantic Scholar is shared by all users and
  is often exhausted (HTTP 429 on 9 Dec 2026: a full run gave up on most requests). The
  script waits 1.1 s between calls and backs off up to 8 times; with a key (`$S2_API_KEY` or
  `~/.config/semantic-scholar/key` on the machine that runs it, never in the repo) it waits
  0.15 s. Requests may therefore wait until a key is available.
