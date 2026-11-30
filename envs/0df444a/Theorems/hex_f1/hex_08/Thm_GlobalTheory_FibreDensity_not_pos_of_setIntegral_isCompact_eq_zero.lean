-- Prove2me | Theorems.hex_f1.hex_08.Thm_GlobalTheory_FibreDensity_not_pos_of_setIntegral_isCompact_eq_zero
-- name    : GlobalTheory.FibreDensity.not_pos_of_setIntegral_isCompact_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:12:50.204566+00:00
-- url     : https://prove2.me/theorems/f108ceb7-849c-5d00-90bb-3b4160f20998
-- title:
--   Fibre Density: not pos of set Integral is Compact eq zero
-- statement:
--   The Fibre Density construction uses the not pos of set Integral is Compact eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ContDensityOnEqFibreIntegral.lean#L9-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ContDensityOnEqFibreIntegral.lean#L9-L31

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_6f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContDensityOnEqFibreIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.FibreDensity

theorem GlobalTheory.FibreDensity.not_pos_of_setIntegral_isCompact_eq_zero {X : Type} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] (ν : Measure X)
    [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν] {B : Set X} (hB : IsOpen B) {h : X → ℝ}
    (hh : ContinuousOn h B) (h0 : ∀ S : Set X, IsCompact S → S ⊆ B → ∫ x in S, h x ∂ν = 0)
    {b : X} (hb : b ∈ B) : ¬ 0 < h b := by sorry
