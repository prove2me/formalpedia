-- Prove2me | Theorems.hex_e3.hex_66.Thm_Auto_aux_reduction_loss_u0
-- name    : Auto.aux_reduction_loss_u0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:45:32.937067+00:00
-- url     : https://prove2.me/theorems/e366c542-2c16-4055-b691-11917bc64e3f
-- title:
--   Auto: aux reduction loss u0
-- statement:
--   The complete one-third loss estimate in the horizontal (`W 0`) case.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1074-L1209
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1074-L1209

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

theorem Auto.aux_reduction_loss_u0 {t0 t1 lam : ℝ} {h : ℕ}
    (hlam : 0 < lam) (ht0 : 0 < t0) (ht1 : 0 < t1)
    (hscale0 : t0 / lam ≤ Real.rpow 2 (-(h : ℝ)))
    (hscale1 : t1 / lam ≤ Real.rpow 2 (-(h : ℝ)))
    (p w1 : ℝ) :
    min 1 (lam⁻¹ * |p|) *
        scaledBracketBumpReal (3 / 2 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) ≤
      2 * Real.rpow 2 (-((h : ℝ) / 3)) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p) := by sorry
