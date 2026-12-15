# Lane 18 — Recognizing which graph sandwich problems are CSPs

**Source:** Manuel Bodirsky and Santiago Guzmán-Pro, *A CSP approach to Graph Sandwich Problems*, Proceedings of the 2026 Annual ACM–SIAM Symposium on Discrete Algorithms (SODA), pp. 2403–2418, [official DOI](https://doi.org/10.1137/1.9781611978971.85). The question is the [third bullet in §9 of arXiv:2510.09128v1, p. 27](https://arxiv.org/pdf/2510.09128v1#page=27), whose [record declares SODA acceptance](https://arxiv.org/abs/2510.09128v1); the question is retained as the [second bullet of v2 §10](https://arxiv.org/html/2510.09128v2#S10).

**Exact scope:** Does an algorithm decide “for a given finite set of finite graphs `F` whether the graph sandwich problem for the class `C` of `F`-free graphs is a CSP?” The initial interrogative is paraphrased; the quoted text is the operative clause, with paper typography normalized.

Here `F`-free means no member of `F` is an **induced** subgraph. “Is a CSP” means equality of the sandwich yes-instance language with the CSP of a fixed 2-edge-coloured template (possibly infinite), not that the problem polynomial-time reduces to a CSP. The question is uniform in finite `F`; it does not require connected obstructions.

**Status before this work (15 December 2026 UTC):** The authors' December 2026 v2 still explicitly lists the question. Targeted searches for the title/identifier with “undecidable,” “Braunfeld,” “point-determining,” “joint embedding,” and “sandwich problem is a CSP” did not identify a prior answer. Braunfeld's 2019 theorem is an input to the new reduction, not a prior resolution: its obstruction lists need not be point-determining. No claim is made about the unelapsed part of December.

**Overlap check:** Reviewed all 122 entries of `../existing_repos.txt`, the materialized sprint lane specifications and target/status files, and targeted public GitHub indexing for this owner/topic; no match. Some sibling lane directories are not materialized on this host, so private or unrecorded assignments cannot be independently checked.
