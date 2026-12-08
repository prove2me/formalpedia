-- Prove2me | Theorems.hex_f2.hex_58.Thm_HarrowNielsenRobust_proposition_4
-- name    : HarrowNielsenRobust.proposition_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:50.133378+00:00
-- url     : https://prove2.me/theorems/f258bd50-91b8-54e4-8587-b0bfece5cae8
-- title:
--   Proposition 4 (corrected: $|R_r(U)-R_r(V)|\le d_M(d_Ad_B)^{5/2}\|U-V\|$) — continuity of random robustness
-- statement:
--   Let $U$ and $V$ be unitary gates on $A\otimes B$ and $d_M=\min(d_A,d_B)$. Then
--   $$|R_r(U)-R_r(V)|\le d_M(d_Ad_B)^{5/2}\,\|U-V\|$$
--   (operator norm).
--
--   Differences from the source:
--   - correction: |R_r(U) − R_r(V)| ≤ d_M d_A³ d_B³ ‖U − V‖² (Eq. (58)) → |R_r(U) − R_r(V)| ≤ d_M (d_A d_B)^{5/2} ‖U − V‖; reason: false as printed: d_A = d_B = 2, V = I, U = exp(iεX⊗X) has Schmidt coefficients (2cos ε, 2 sin ε), R_r(U) = 8 sin 2ε, R_r(I) = 0, ‖U − I‖ = 2 sin(ε/2); at ε = 0.01 the left side is 0.160 and the right side 0.0128 (linear vs quadratic in ε). Eq. (60) drops a square root: Cauchy–Schwarz gives Σ_j|u_j − v_j| ≤ d_M (Σ_j (u_j − v_j)²)^{1/2} ≤ d_M √(d_A d_B) ‖U − V‖ by Eq. (61) and Proposition 1; with Eq. (59) this gives the corrected bound (see DISPROOF.md)
--   - encoding: |R_r(U) − R_r(V)| for real robustness values → |(randomRob (adU U)).toReal − (randomRob (adU V)).toReal|; reason: R_r of a unitary is finite (≤ d_A²d_B²/2)
--   - encoding: systems A, B of dimensions d_A, d_B ≥ 1 (p. 2) → finite nonempty index types a, b with d_A = card a, d_B = card b; reason: every finite-dimensional system is ℂ^n for a finite basis; nonemptiness is the standing assumption d ≥ 1 (excludes only the degenerate zero-dimensional case)
-- source:
--   arXiv:quant-ph/0301108v1, Proposition 4, p. 10

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Proposition 4 (continuity of random robustness), arXiv:quant-ph/0301108v1, p. 10 (corrected:
`d_M (d_A d_B)^{5/2} ‖U − V‖` in place of the false `d_M d_A³ d_B³ ‖U − V‖²`). For unitary gates `U`,
`V` on `A ⊗ B`, `|R_r(U) − R_r(V)| ≤ d_M (d_A d_B)^{5/2} ‖U − V‖`, where `d_M = min(d_A, d_B)`. -/
theorem proposition_4 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b]
    (U V : Matrix (a × b) (a × b) ℂ) (hU : U ∈ Matrix.unitaryGroup (a × b) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (a × b) ℂ) :
    |(randomRob (adU U)).toReal - (randomRob (adU V)).toReal| ≤
      (min (Fintype.card a) (Fintype.card b) : ℝ) *
        ((Fintype.card a : ℝ) * Fintype.card b) ^ ((5 : ℝ) / 2) * opNorm (U - V) := by sorry

end HarrowNielsenRobust
