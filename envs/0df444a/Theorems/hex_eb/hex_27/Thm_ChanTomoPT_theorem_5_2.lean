-- Prove2me | Theorems.hex_eb.hex_27.Thm_ChanTomoPT_theorem_5_2
-- name    : ChanTomoPT.theorem_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:53:28.841576+00:00
-- url     : https://prove2.me/theorems/eb278d23-0403-5b48-9ab0-9f957b0885ed
-- title:
--   Theorem 5.2 — a Type I packing net of size exp(d1²/750197760001) with Choi distance ≥ ε/1983000
-- statement:
--   Suppose $\varepsilon\le1/39660$. There is a finite $N\subseteq\{V_{\varepsilon,U}\mid U\in\mathbb U_{d_1'}\}$ with $|N|\ge\exp(d_1^2/750197760001)$ such that for $V_x\ne V_y\in N$, $\mathcal E_x=\operatorname{tr}_{anc}(V_x(\cdot)V_x^\dagger)$, $\mathcal E_y=\operatorname{tr}_{anc}(V_y(\cdot)V_y^\dagger)$: $\frac1{d_1}\|C_{\mathcal E_x}-C_{\mathcal E_y}\|_1\ge\varepsilon/1983000$.
--
--   Differences from the source:
--   - reading: the Section 5.1 construction with its standing assumptions → d1 ≤ r d2, 3 r d2 ≤ 4 d1, 2r ≤ d1 d2 (55), ε > 0; reason: section standing assumptions (55) and the subsection regime are binders (trap 19)
--   - encoding: finite subset N of {V_{ε,U}} → a Finset of matrices each equal to some V_{ε,U}; reason: Lean encoding
--   - encoding: positive integers d1, d2, r → hypotheses 0 < d1, 0 < d2, 0 < r; reason: Lean natural numbers include 0; the paper's dimensions are positive
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Theorem 5.2, p. 39

import Mathlib
import Definitions.hex_96.hex_0a.Def_ChanTomoPT_choi
import Definitions.hex_b6.hex_65.Def_ChanTomoPT_Sec51
import Definitions.hex_a1.hex_81.Def_ChanTomoPT_Dilation

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Theorem 5.2** (arXiv:2604.17369v2, Theorem 5.2, p. 39). Suppose `ε ≤ 1/39660`. There is a
finite subset `N` of `{V_{ε,U} | U ∈ U_{d1′}}` (Eq. (58)) with `|N| ≥ exp(d1² / 750197760001)` such
that for all `V_x ≠ V_y ∈ N`, with `E_x = tr_anc(V_x(·)V_x†)` and `E_y = tr_anc(V_y(·)V_y†)`,
`(1/d1) ‖C_{E_x} − C_{E_y}‖₁ ≥ ε / 1983000` (59).

The §5.1 regime `d1 ≤ r d2 ≤ (4/3) d1`, the standing assumption (55) `r ≤ d1 d2 / 2` and positive dimensions are hypotheses; the Type I construction (Eq. (58)) uses `ε ∈ (0, 1/2)`. -/
theorem theorem_5_2 (d1 d2 r : ℕ) (hd1 : 0 < d1) (hd2 : 0 < d2) (hr : 0 < r) (hlo : d1 ≤ r * d2)
    (hhi : 3 * (r * d2) ≤ 4 * d1) (h55 : 2 * r ≤ d1 * d2) (ε : ℝ) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 39660) :
    ∃ N : Finset (Matrix (Fin d2 × Fin r) (Fin d1) ℂ),
      (∀ V ∈ N, ∃ U : Matrix.unitaryGroup (Fin (dPrime d1)) ℂ, V = V51 d1 d2 r ε U) ∧
      Real.exp ((d1 : ℝ) ^ 2 / 750197760001) ≤ N.card ∧
      ∀ Vx ∈ N, ∀ Vy ∈ N, Vx ≠ Vy → ε / 1983000 ≤ choiDist (contract Vx) (contract Vy) := by sorry

end ChanTomoPT
