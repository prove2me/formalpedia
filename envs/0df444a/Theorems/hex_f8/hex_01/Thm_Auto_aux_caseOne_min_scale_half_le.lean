-- Prove2me | Theorems.hex_f8.hex_01.Thm_Auto_aux_caseOne_min_scale_half_le
-- name    : Auto.aux_caseOne_min_scale_half_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:35:36.841934+00:00
-- url     : https://prove2.me/theorems/f801d115-63ac-4d8e-8556-39f63c488b50
-- title:
--   Auto: aux case One min scale half le
-- statement:
--   The Auto construction uses the aux case One min scale half le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3032-L3071
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3032-L3071

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.aux_caseOne_min_scale_half_le {t lam : ℝ} {h : ℕ} (ht : 0 < t) (hlam : 0 < lam)
    (hscale : t / lam ≤ Real.rpow 2 (-(h : ℝ))) (p : ℝ) :
    min 1 (lam⁻¹ * |p|) ≤ Real.rpow 2 (-((h : ℝ) / 2)) *
      Real.sqrt (1 + t⁻¹ * |p|) := by sorry
