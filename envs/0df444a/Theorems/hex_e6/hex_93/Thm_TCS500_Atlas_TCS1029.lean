-- Prove2me | Theorems.hex_e6.hex_93.Thm_TCS500_Atlas_TCS1029
-- name    : TCS500.Atlas.TCS1029
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T18:02:32.322344+00:00
-- url     : https://prove2.me/theorems/e693f087-c375-5e19-b1a3-3e1ccdbaeb24
-- title:
--   A quasipolynomial bound for triangle removal (TCS-1029)
-- statement:
--   Do there exist constants $C>0$ and $0<\varepsilon_0\le 1/2$ such that for every $0<\varepsilon\le\varepsilon_0$, every $n\ge1$, and every simple undirected graph on $n$ vertices, if at least $\varepsilon n^2$ edges must be deleted to make the graph triangle-free, then the graph contains at least
--   $$
--   n^3\exp\!\left(-C\bigl(\log(1/\varepsilon)\bigr)^2\right)
--   $$
--    unordered triangles?
--
--   ### Definitions and conventions
--
--   The graph has neither loops nor multiple edges. A triangle is a three-element subset of the vertices with all three edges present. Count each such subset once. The distance is the minimum number of undirected edges whose deletion destroys all triangles. The premise compares this integer directly with $\varepsilon n^2$, counting each deleted edge once. The logarithm is natural. The same constants must work for all real $\varepsilon$ in the stated range and all positive integer graph orders.
--
--   ### Answer criterion
--
--   Prove or refute the displayed universal lower bound in Lean. A negative answer must give, for every proposed $C>0$ and every admissible cutoff $\varepsilon_0$, a choice of $n,\varepsilon,G$ meeting the deletion premise and violating the triangle count.
-- source:
--   TCS-1029, A quasipolynomial bound for triangle removal. https://vaclavrozhon.github.io/atlas/#TCS-1029
--   Oded Goldreich Introduction to Property Testing (April 2017 manuscript) 2017 Definition 8.2, printed p. 163; Definition 8.16, Open Problem 8.17, Theorem 8.18 and footnotes 39–42, printed pp. 182–183 (PDF pp. 209–210). Local saved edition: library/pdf/goldreich2017.pdf. https://www.wisdom.weizmann.ac.il/~oded/PDF/pt-v3.pdf
--   Jacob Fox A new proof of the graph removal lemma 2011 arXiv:1006.1300v2, 31 December 2010, Theorem 1, p. 2; Annals of Mathematics 174 (2011), 561–579. The v2 theorem has a height coefficient involving the fourth power of the pattern order; only its logarithmic-height asymptotic is used here. https://arxiv.org/abs/1006.1300
--   Jacob Fox; Yuval Wigderson Minimum degree and the graph removal lemma 2023 arXiv:2105.09194v2, 25 February 2022, Introduction and Theorems 1.1–1.3, pp. 1–3; Journal of Graph Theory 102 (2023), 648–665. The linear removal bound assumes a minimum-degree threshold. https://arxiv.org/abs/2105.09194
--   Lior Gishboliner; Asaf Shapira Polynomial Property Testing 2025 23 August 2025, Section 3.1 and Theorem 3.1: the bipartite/nonbipartite polynomial-testability dichotomy; not matching quantitative bounds for each fixed pattern. https://arxiv.org/html/2508.16878v1
--   Lior Gishboliner; Asaf Shapira Hypergraph removal with polynomial bounds 2025 Mathematical Proceedings of the Cambridge Philosophical Society 178 (2025), 321–330, published online 28 April 2025; abstract and introduction. Classifies polynomial ordinary hypergraph removal, without determining sharp graph-removal growth. https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/hypergraph-removal-with-polynomial-bounds/AA404A0C00FFA07E0E5C7CB03DBF1A6F

import Definitions.hex_98.hex_bd.Def_TCS500_Target_1029

theorem TCS500.Atlas.TCS1029 :
    TCS500.Full.D.quasipolynomialTriangleRemoval := by sorry
