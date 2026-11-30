-- Prove2me | Theorems.hex_fc.hex_af.Thm_Auto_aux_reductionNKernel_caseOne_cancellation
-- name    : Auto.aux_reductionNKernel_caseOne_cancellation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:44:26.830477+00:00
-- url     : https://prove2.me/theorems/fcaf3c28-269d-54f6-afc4-cc5e594e6878
-- title:
--   Auto: aux reduction NKernel case One cancellation
-- statement:
--   The rotated-coordinate cancellation formula for `reductionNKernel`, used
--   to gain the small mean-difference factor when the reduction scale is positive.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L748-L781
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L748-L781

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reductionNKernel_caseOne_cancellation {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (h : ℕ) (j : ℤ) (w₀ w₁ : ℝ) :
    reductionNKernel n D h j (w₀ - w₁, w₀ + w₁) =
      ∫ p : ℝ, (rhoKernel n D.a h j (w₀ + p) - rhoKernel n D.a h j w₀) *
        D.kernel j (-w₁ - p, w₁ - p) := by sorry
