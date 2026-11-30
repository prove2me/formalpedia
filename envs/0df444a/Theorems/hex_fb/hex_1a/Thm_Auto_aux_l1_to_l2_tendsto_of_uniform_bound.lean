-- Prove2me | Theorems.hex_fb.hex_1a.Thm_Auto_aux_l1_to_l2_tendsto_of_uniform_bound
-- name    : Auto.aux_l1_to_l2_tendsto_of_uniform_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:00:26.908418+00:00
-- url     : https://prove2.me/theorems/fb1a0508-0441-5809-a719-bc348ea03257
-- title:
--   Auto: aux l1 to l2 tendsto of uniform bound
-- statement:
--   The Auto construction uses the aux l1 to l2 tendsto of uniform bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L812-L842
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L812-L842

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

theorem Auto.aux_l1_to_l2_tendsto_of_uniform_bound
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (e : ι → ℝ → ℝ) (D : ℝ)
    (hInt : ∀ᶠ i in l, Integrable (e i))
    (hMeas : ∀ᶠ i in l, AEStronglyMeasurable (e i))
    (hBound : ∀ᶠ i in l, ∀ᵐ x : ℝ, ‖e i x‖ ≤ D)
    (hL1 : Tendsto (fun i => ∫ x : ℝ, ‖e i x‖) l (nhds 0)) :
    Tendsto (fun i => eLpNorm (e i) 2 volume) l (nhds 0) := by sorry
