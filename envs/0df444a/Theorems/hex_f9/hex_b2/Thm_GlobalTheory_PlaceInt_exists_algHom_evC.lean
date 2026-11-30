-- Prove2me | Theorems.hex_f9.hex_b2.Thm_GlobalTheory_PlaceInt_exists_algHom_evC
-- name    : GlobalTheory.PlaceInt.exists_algHom_evC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:00:08.081198+00:00
-- url     : https://prove2.me/theorems/f9b2b6e4-2aa1-5703-81a4-39cb87f295f0
-- title:
--   Place Int: exists alg Hom ev C
-- statement:
--   The Place Int construction uses the exists alg Hom ev C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/MvPowerSeriesSubstConstTermsLocalAlgHomSpec.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/MvPowerSeriesSubstConstTermsLocalAlgHomSpec.lean#L60-L67

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_25.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesEvalOfPowMem
import Definitions.hex_6e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CohenStructureFiniteOverNormalCompleteSubring
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PlaceInt
variable {V : Type} [CommRing V] [IsLocalRing V]
variable [IsNoetherianRing V] [IsAdicComplete (maximalIdeal V) V]
variable {σ τ : Type} [Finite σ] [Finite τ]

theorem GlobalTheory.PlaceInt.exists_algHom_evC (a : σ → MvPowerSeries τ V)
    (ha : ∀ j, MvPowerSeries.constantCoeff (a j) ∈ maximalIdeal V) :
    ∃ ψ : MvPowerSeries σ V →ₐ[V] MvPowerSeries τ V, ∀ j, ψ (MvPowerSeries.X j) = a j := by sorry
