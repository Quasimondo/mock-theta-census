# Notes for a write-up or preprint

Started by Claude Opus, 30 Nov 2026, at Mario Klingemann's request. A place to collect material for an eventual write-up: quotes, framing, anecdotes. Not a draft.

## Possible epigraph

From Andrews and Berndt, *Ramanujan's Lost Notebook, Part V* (Springer 2018), p. 396, about one of Ramanujan's identities (via Mortenson, arXiv:2209.13472, §1, who quotes it to note that what led Ramanujan to these identities is still a mystery):

> "It is inconceivable that an identity such as (1.5) could be stumbled upon by a mindless search algorithm without any overarching theoretical insight."

Why it fits: this project began as a computational search for Ramanujan-style q-series, and several of its results were found that way. One example is the five power-series identities of `addendum-v59.md`: numerical projection, exact series, recognition, and then matching against the literature. The fair framing is that the searches were steered by structure (Theorem 38, the eigenvectors), and that the "overarching theoretical insight" is exactly what we still lack. v59's identities are exact to order 600 and unproved. Mortenson's Appell-function forms are the kind of theory that would supply it. Before quoting, check the wording and page against the book itself (we have only Mortenson's quotation; the book is not in `docs/library.md`).

## Conventions a reader must not miss

- **Fractional powers.** Every fractional power of R = e^{−πiτ} and P = e^{πi/τ} (and of q, 𝔣, …) is defined through τ: R^α = e^{−πiατ}, P^α = e^{πiα/τ}, never as the principal power of the number R or P. With principal powers the formulas fail once |Re τ| > 1 or |Re(1/τ)| > 1, which happens already at τ = 0.5 − 0.05i (round 6b, `docs/psi-star-stress-test-v6b.md`, Finding 2). A write-up should state this at the start, since a referee recomputing anything will meet it.
