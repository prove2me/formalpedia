-- Prove2me | Theorems.hex_f7.hex_a8.Thm_Auto_aux_aToLambda_explicit
-- name    : Auto.aux_aToLambda_explicit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:38:09.784457+00:00
-- url     : https://prove2.me/theorems/f7a83371-c1d4-51e3-b26f-d740d47985d3
-- title:
--   Auto: aux a To Lambda explicit
-- statement:
--   The Auto construction uses the aux a To Lambda explicit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L669-L715
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L669-L715

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open aux_aToLambda

theorem Auto.aux_aToLambda_explicit {d : ℕ} (phi : SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ) :
    eLpNorm (twistedAverage phi (fun i x ↦ f i x)) 2 volume ^ 2 =
      ENNReal.ofReal
        (prismForm (d + 1) 1 (by omega) (by omega)
          (fun y ↦ phi (y.1 0) * phi (y.2 0))
          (fun i x ↦ transformedFunctions f i x)) := by sorry
