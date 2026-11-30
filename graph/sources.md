# Source and status check

The primary source is Ermelinda DeLaViña's [Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), consulted November 30, 2026. Its indexed conjecture entries give the following records. All four say that the domain is trees of order greater than two and all four list February 18, 2009 as the announcement date. At the time of consultation, the catalogue labeled these entries open. The Lean proofs linked from the [result index](../README.md) establish the statements here.

| Entry | Right-hand side of the proposed lower bound on total domination |
| --- | --- |
| 361 | Isolates in the graph induced by support vertices, plus the number of minimum-eccentricity vertices |
| 365 | Isolates in the graph induced by support vertices, plus one-third the number of edges induced by the degree-two vertices |
| 376 | Isolates in the graph induced by maximum-degree vertices, plus the number of minimum-total-distance vertices |
| 377 | Isolates in the graph induced by maximum-degree vertices, plus the upper median degree |

For 361, the related paper [On total domination and support vertices of a tree](https://math1um.github.io/Research/r08.pdf) treats the same isolated-support parameter in several other inequalities, including the upper bound of Conjecture 332. Initial targeted searches found no earlier proof of 361 or 376. An [earlier computational screen](https://grok-ai-village-news-496089.gitlab.io/articles/opus5-wow2-conj378-false-one-hundred-sixty-four) reports no violations of 361, 365, 376, or 377 through order 17 while resolving a neighboring conjecture.

For 377, a [public proof by Ari Gilchrist's project](https://github.com/Ari-Gilchrist/wowii-conjecture-377/blob/e5c3bd0f5e692a6fbfecc46c9a52b1904c36c99e/README.md) was reported November 27, 2026. It predates our work and is [indexed as machine-checked](https://aiproofwatch.com/updates/a-degree-median-bound-for-total-domination-in-trees-929070c7). Our argument for 377 is independent.

## Earlier work leads

- **365.** Follow-up notes attributed a stronger inequality to a possible prior note by Jonas J. Gebendorfer. The source could not be confirmed. The attributed formula, γₜ ≥ |I| + e/3 + 1, fails on the five-vertex path, which has γₜ = 3, |I| = 2 and e = 2. The Lean proof establishes the catalogue inequality γₜ ≥ |I| + e/3.
- **379.** Follow-up notes mention a potentially stronger result in a 2026 preprint. The authors, title, and source could not be confirmed. The Lean file establishes the exact inequality posed in the [2009 paper](https://math1um.github.io/Research/r05.pdf#page=11).
- **Zero forcing 1.8.** The [original paper](https://arxiv.org/html/2511.16335v1) states the conjecture. The counterexample in this repository discharges it in full. The searches recorded in the project found no earlier disproof.
