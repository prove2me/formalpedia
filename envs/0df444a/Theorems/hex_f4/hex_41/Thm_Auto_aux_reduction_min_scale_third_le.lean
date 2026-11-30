-- Prove2me | Theorems.hex_f4.hex_41.Thm_Auto_aux_reduction_min_scale_third_le
-- name    : Auto.aux_reduction_min_scale_third_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:30:29.059141+00:00
-- url     : https://prove2.me/theorems/f44163ae-4e80-5739-9a26-663d69897da2
-- title:
--   Auto: aux reduction min scale third le
-- statement:
--   A scale-ratio loss is bounded by a (1/3)-power bracket loss.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L851-L896
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L851-L896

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

theorem Auto.aux_reduction_min_scale_third_le {t lam : ℝ} {h : ℕ}
    (ht : 0 < t) (hlam : 0 < lam)
    (hscale : t / lam ≤ Real.rpow 2 (-(h : ℝ))) (p : ℝ) :
    min 1 (lam⁻¹ * |p|) ≤ Real.rpow 2 (-((h : ℝ) / 3)) *
      Real.rpow (1 + t⁻¹ * |p|) (1 / 3 : ℝ) := by sorry
