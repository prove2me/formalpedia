-- Prove2me | Theorems.hex_ed.hex_ba.Thm_Auto_aux_scaled_convolution_eq_shear
-- name    : Auto.aux_scaled_convolution_eq_shear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:04.893298+00:00
-- url     : https://prove2.me/theorems/edba675d-ffaf-5501-8b58-fc74d2385461
-- title:
--   Auto: aux scaled convolution eq shear
-- statement:
--   The Auto construction uses the aux scaled convolution eq shear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L640-L686
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L640-L686

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.aux_scaled_convolution_eq_shear
    (f psi : ℝ → ℝ) (_hf : Integrable f) (hfm : Measurable f)
    (hpsi : Integrable psi) (_hpsim : Measurable psi)
    (C : ℝ) (hC : ∀ z : ℝ, |f z| ≤ C)
    (hmass : ∫ y : ℝ, psi y = 1)
    (t : ℝ) (ht : 0 < t) (x : ℝ) :
    (∫ p : ℝ, f (x - p) * aux_realRescaled t psi p) - f x =
      ∫ y : ℝ, psi y * (f (x - t * y) - f x) := by sorry
