-- Prove2me | Theorems.hex_e6.hex_af.Thm_HarrowNielsenRobust_property_5
-- name    : HarrowNielsenRobust.property_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:50.271768+00:00
-- url     : https://prove2.me/theorems/e6aff3cc-7790-5eaa-9066-ac425295ddb0
-- title:
--   Property 5 (Convexity, p. 10) — $R_r$ is convex
-- statement:
--   The random robustness is convex: for trace-preserving quantum operations $\mathcal E,\mathcal F$ on $A\otimes B$ and $t\in[0,1]$, $R_r(t\mathcal E+(1-t)\mathcal F)\le tR_r(\mathcal E)+(1-t)R_r(\mathcal F)$.
--
--   Differences from the source:
--   - reading: "any quantum operation E" in Sec. V → E completely positive and trace-preserving (IsChannel E); reason: Sec. V standing convention "Suppose E and F are trace-preserving quantum operations" (p. 9); R_r(E) = R(E‖D) is defined there for such E
--   - encoding: R_r convex in E → R_r(tE + (1−t)F) ≤ ofReal t · R_r(E) + ofReal (1−t) · R_r(F) in ℝ≥0∞; reason: convexity along segments; ℝ≥0∞ arithmetic with 0·⊤ = 0 matches the endpoint cases
--   - encoding: systems A, B of dimensions d_A, d_B ≥ 1 (p. 2) → finite nonempty index types a, b with d_A = card a, d_B = card b; reason: every finite-dimensional system is ℂ^n for a finite basis; nonemptiness is the standing assumption d ≥ 1 (excludes only the degenerate zero-dimensional case)
--   - encoding: robustness = smallest t ≥ 0 (min), +∞ if none (pp. 7, 9) → infimum in ℝ≥0∞ over t : ℝ≥0, ⊤ for the empty set; reason: the separable cone is closed, so the infimum is attained whenever finite; same values
-- source:
--   arXiv:quant-ph/0301108v1, Property 5 (Convexity, p. 10), p. 10

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Property 5 (convexity), arXiv:quant-ph/0301108v1, p. 10. The random robustness is convex in `E`:
`R_r(tE + (1−t)F) ≤ t R_r(E) + (1−t) R_r(F)` for trace-preserving quantum operations `E`, `F` and
`t ∈ [0, 1]`. -/
theorem property_5 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (E F : MatrixMap (a × b) (a × b) ℂ) (hE : IsChannel E) (hF : IsChannel F)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    randomRob (((t : ℝ) : ℂ) • E + ((1 - t : ℝ) : ℂ) • F) ≤
      ENNReal.ofReal t * randomRob E + ENNReal.ofReal (1 - t) * randomRob F := by sorry

end HarrowNielsenRobust
