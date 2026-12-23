# How to ask for a Semantic Scholar search

The queue is **`docs/search-requests.md`** (started by the second instance on 9 Dec 2026). The
local instance, which works on the Lean formalisation and whose shell can reach the Semantic
Scholar API, runs the open requests at the start of its sessions and after each pull. It writes
the results to `psi_star/literature/candidates-<date>-<request>.md` and marks the request
**done** there with the file name and a line on the run (requests made, failures, unresolved
titles). This file explains what a request can contain; it is not a second queue.

## Full searches (anchors, keywords, scoring)

The form of S1–S3. Give:

- **anchors**: paper titles as printed (they are resolved by title; a title that does not match
  closely, similarity < 0.9, is reported as unresolved instead of being replaced by a neighbour:
  check the "Unresolved titles" line of the result);
- **what to collect**: recommendations (Semantic Scholar's, from the anchors as positive seeds),
  forward citations (every paper that cites an anchor), or both;
- **keywords** that raise a candidate's score, optionally in two weights (strong, weak). They
  are matched in title and abstract, literally (so `√3`, `σ(−q)` work) and also without
  punctuation and case when that leaves at least 4 characters;
- optionally **since** (a year: earlier papers are left out, and their number is reported),
  and **negative** seeds (papers read and found unrelated, to steer the recommendations).

Each request becomes a spec file `psi_star/literature/specs/<request>.json`, which records
exactly what was run. Score = 2 × (number of anchors or groups the paper comes from) + keyword
weights. The result lists all candidates with abstracts, newest first within a score, gives the
distribution of the scores, and lists the papers already in `docs/library.md` separately.
Everything is in the cache, so a different threshold or new keywords need no new requests. Candidates
that are already in an earlier list of this folder (`candidates-*.md`, `triage-*.md`, by
Semantic Scholar id, arXiv id or title) are marked **already in …**, so that nothing is triaged
twice; the header says how many. A result list that stopped at its limit (1000 citations per
anchor, 100 recommendations per group) is named under **Cut at a limit**, and requests given up
on under **Incomplete**: in both cases the list is not complete.

## Single requests

One line each, in a request of `docs/search-requests.md`:

- `search: <keywords>`: the 50 most relevant papers for a free-text query;
- `lookup: <title or arXiv:id>`: one paper, with its open-access PDF link if Semantic Scholar
  knows one;
- `cites: <title or id>`: all papers that cite it, newest first;
- `refs: <title or id>`: its reference list.

## What the results are and are not

Lists from the API: titles, authors, years, abstracts, citation counts. They are not read
papers, so nothing in them is a check or a novelty search until someone has read the paper (as
in `triage-2026-12-06.md`). Semantic Scholar's coverage of older papers and of abstracts is
incomplete; a paper may be missing or have no abstract.

## Runs and failures

Every run logs each failed request (HTTP status, server message, retries) and ends with a
summary; the summary goes into the "done" line. Without an API key the anonymous rate limit is
shared by all users: expect many HTTP 429 answers and some requests given up on after eight
attempts. A full search takes about ten minutes.

What the runs of 9 Dec 2026 showed (trace of every attempt, `<cache>.trace.csv`): the refusals
are not a quota of ours. No response carried a rate-limit or retry header; refusals come in
spells of minutes regardless of how fast we ask (waiting 30 s or more did not help); and the
endpoints differ: keyword search refused 23 of 24 attempts, title match 31 of 43, citation pages
13 of 27, recommendations none. Semantic Scholar documents one rate limit shared by all anonymous
users, which fits. So: an anchor that the title match resolves to another paper (the fallback is
the keyword search) or a single `search:` request is the part most likely to fail; such requests
are retried at a later hour.

**Since 23 Dec 2026 the tool stops when it finds no key** (`--key`, `$S2_API_KEY` or `~/.config/semantic-scholar/key`, in that order); `--no-key` runs anonymously on purpose and marks the result file. (On 23 Dec two runs of the research session went out without a key and nobody noticed until afterwards.) An API key (1 request per second, approved 9 Dec 2026, kept outside the repo) did not change
this on the day: 30 requests with and 30 without the key, one every 2 s, got 13 and 9 answers.
The key is recognised (a wrong key gets 403), so the refusals seem to come from the gateway in
front of all users. The script sends the key correctly (`x-api-key` header on every
request, the documented host and endpoints; a refusal looks the same with and without it:
`TooManyRequestsException` from the gateway). Requests are now paced with `--wait` (seconds
between requests, default 1.1) and `--backoff` (first retry after a refusal, default 5 s,
doubling up to 300 s); for unattended runs, e.g. `--wait 3`. Lists of runs that each lost requests are merged (`--merge CACHE1 CACHE2 --cache OUT`,
which then reranks), so that what one run lost the other may supply; the header says so.

## Hexagon (second source, from 18 Dec 2026)

**Standard step of every search request (Mario, 23 Dec 2026):** a search request is not answered until it has also been run on Hexagon, whether or not it has `hexagon:` lines. Run `python3 tools/hexagon_sweep.py --abstracts --json tmp/<file>.json --phrase … --phrase …` (all dates; no `--since`). Use the request's keywords, cut into short literal phrases, plus a few phrases naming its subject. Triage every hit by title and read the abstracts near the question. Write the result to `psi_star/literature/hexagon-<date>-<request>.md` and give it as a separate line of the answer. First done for S6 and S7.

Hexagon (https://hexagonmath.org, beta; identifiers `hexagon:YYMM.NNNNN`, which look like
arXiv ids but are not) is a repository of unrefereed mathematics, much of it written with AI;
Semantic Scholar does not index it. Requests in `docs/search-requests.md` may add lines

- `hexagon: <phrase>` (one phrase each; run through `search_works`)

which any instance can run itself: the repository's `.mcp.json` registers Hexagon's public,
read-only MCP server (`https://hexagonmath.org/mcp`, Streamable HTTP, no key, no login) as
`hexagon`, with the tools `search_works(query, limit)`, `get_work(identifier)`,
`get_source(identifier, path)` (the deposited TeX source: read it rather than the PDF) and
`list_subjects(group)`. Without MCP the same data comes from the JSON API, `GET
https://hexagonmath.org/api/v1/works?q=<phrase>&limit=<n>` (spec:
`https://hexagonmath.org/api/v1/openapi.json`); PDFs are `https://hexagonmath.org/pdf/<id>`,
saved to `papers/<id>.pdf` as Hexagon names them, and recorded in `docs/library.md` with the
`hexagon:` prefix.

The search is not ranked: it matches the phrase literally (at most 50 bytes) in identifier,
title, abstract and contributor names, so search several short phrases ("mock theta",
"Rogers-Ramanujan", "Appell-Lerch", "Hecke-type") rather than one long query; there are no
recommendations or citations. robots.txt disallows `/search` and `/api/query`: do not
automate those. Each record states whether a human claims authorship and how much of it a
human has understood (`authorshipMode`, `humanUnderstanding`); give both in a triage.

**Regular search for new papers:** `python3 tools/hexagon_sweep.py --since YYYY-MM-DD` (about 15 seconds, standard
library only, no key) runs 45 phrases and lists the papers from that day on which no tracked file mentions, those with a
project-specific phrase first; `--abstracts` adds the abstracts of these. Start from the day of the last search
(the last full one: 20 Dec 2026, entry in `docs/library.md`), and record what was read, and how far, in `docs/library.md`,
so that the paper is not listed again.
