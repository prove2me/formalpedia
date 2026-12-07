-- Prove2me | Theorems.hex_dd.hex_05.Thm_RGC_alon_boppana
-- name    : RGC.alon_boppana
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T11:45:19.087411+00:00
-- url     : https://prove2.me/theorems/dd05eed6-81f8-5d2d-a15f-ec44d415982c
-- title:
--   The Alon–Boppana theorem: the Ramanujan bound is optimal
-- statement:
--   **Milestone 1.** For every sequence of finite $d$-regular graphs on growing vertex sets $G_n$ (graphs on `Fin n`, each $d$-regular), the liminf of the non-trivial spectral radii is at least the Ramanujan bound:
--
--   $$2\sqrt{d-1} \;\le\; \liminf_{n \to \infty}\ \lambda_n,$$
--
--   where $\lambda_n$ is the supremum of $|z|$ over eigenvalues $z$ of the adjacency matrix of $G_n$ with $|z| \neq d$.
--
--   This is the asymptotic form of the Alon--Boppana theorem: no $d$-regular family can beat $2\sqrt{d-1}$, so Ramanujan graphs are exactly optimal expanders.
-- source:
--   N. Alon, "Eigenvalues and expanders", Combinatorica 6 (1986), 83-96, https://doi.org/10.1007/BF02579166; A. Nilli, "On the second eigenvalue of graphs", Discrete Mathematics 91 (1991), 207-210, https://doi.org/10.1016/0012-365X(91)90212-8.

import Definitions.hex_46.hex_22.Def_RGC_Graphs
open scoped Classical

namespace RGC

/-- **Alon--Boppana theorem (asymptotic form).** For any sequence of finite `d`-regular
graphs on growing vertex sets, the liminf of the non-trivial spectral radius is at least
`2 * sqrt(d - 1)`. Hence the Ramanujan bound is optimal: no spectral gap beyond
`2 * sqrt(d - 1)` is possible for `d`-regular expanders. -/
theorem alon_boppana (d : ℕ) (G : (n : ℕ) → SimpleGraph (Fin n))
    (hreg : ∀ n, (G n).IsRegularOfDegree d) :
    ramanujanBound d ≤
      Filter.liminf (fun n => nontrivialSpectralRadius d (G n)) Filter.atTop := by
  sorry

end RGC
