-- Prove2me | Theorems.hex_f7.hex_48.Thm_GlobalTheory_ConjScalesMeasure_eq_smul_map_haar
-- name    : GlobalTheory.ConjScalesMeasure.eq_smul_map_haar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:34:18.031981+00:00
-- url     : https://prove2.me/theorems/f74884a9-2c4c-541f-a873-c258fd6d6f97
-- title:
--   Conj Scales Measure: eq smul map haar
-- statement:
--   The Conj Scales Measure construction uses the eq smul map haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryJMapConjEqSmulOfNormalizing.lean#L7-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryJMapConjEqSmulOfNormalizing.lean#L7-L33

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_aa.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryJMapConjEqSmulOfNormalizing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.ConjScalesMeasure

theorem GlobalTheory.ConjScalesMeasure.eq_smul_map_haar {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (M : Subgroup G) [LocallyCompactSpace M] (hM : IsClosed (M : Set G)) (μ : Measure G)
    (hμ : μ (M : Set G)ᶜ = 0)
    (hinv : ∀ s ∈ M, μ.map (fun g => s * g) = μ) [IsFiniteMeasureOnCompacts μ] :
    ∃ c : NNReal, μ = (c : ENNReal) • (Measure.haar : Measure M).map (Subtype.val : M → G) := by sorry
