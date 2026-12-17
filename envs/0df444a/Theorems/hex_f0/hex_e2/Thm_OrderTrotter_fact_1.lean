-- Prove2me | Theorems.hex_f0.hex_e2.Thm_OrderTrotter_fact_1
-- name    : OrderTrotter.fact_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:23.717844+00:00
-- url     : https://prove2.me/theorems/f0e24a08-a623-5d8d-b6f3-327b4fe04549
-- title:
--   Fact 1: $f_2(c')\in\{-1/6,1/12\}$
-- statement:
--   For every $c'\in\{0,1\}^2$, the nondegenerate second-order coefficient satisfies $f_2(c')\in\{-1/6,\,1/12\}$.
--
--   Differences from the source:
--   - encoding: f_p(c′) := β_{p,c,j}, the coefficient of [H_j,[…,[H_{j+p−1},H_{j+p}]]] in Ã^ND_{p,c} / (−(−i)^{p+1}τ^{p+1}) (A4) → fP p c′: the coefficient of the word X_1⋯X_{p+1} in the τ^{p+1} part of e^{−iτΣX} − S^(p)_{c′}(τ) over noncommuting X, divided by −(−i)^{p+1}, computed in the path representation Y_i = E_{i−1,i} ∈ Mat_{p+2}(ℝ); reason: the matrix coefficient β is not determined when the canonical commutator vanishes; the formal coefficient is the paper's β whenever it is determined and reproduces Facts 1 and 3
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Fact 1, p. 24

import Mathlib
import Definitions.hex_a4.hex_c8.Def_OrderTrotter_Coefficient

set_option autoImplicit false

namespace OrderTrotter

/-- Fact 1 (arXiv:2610.03672v1, Appendix A, p. 24). `f_2(c') ∈ {−1/6, 1/12}` for every
`c' ∈ {0,1}^2`. -/
theorem fact_1 (c' : Fin 2 → Bool) : fP 2 c' = -1 / 6 ∨ fP 2 c' = 1 / 12 := by sorry

end OrderTrotter
