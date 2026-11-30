-- Prove2me | Theorems.hex_db.hex_f0.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_act_rm
-- name    : CompanionTheory.PlacePermOperatorBicommutantSpan.act_rm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:15:28.560403+00:00
-- url     : https://prove2.me/theorems/dbf07ac4-2332-58f4-b8c5-00f903cbdc1f
-- title:
--   Place Perm Operator Bicommutant Span: act rm
-- statement:
--   The Place Perm Operator Bicommutant Span construction uses the act rm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ThetaDilations/HfSubSmul.lean#L132-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ThetaDilations/HfSubSmul.lean#L132-L136

import Definitions.hex_c4.hex_9d.Def_CompanionTheory_AutomorphicTheory_ThetaDilations_ParAlg
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_4a.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnitaryOrbits_InclRAlgebraMap
import Definitions.hex_87.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnitaryOrbits_StLamOf
import Definitions.hex_b1.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnitaryOrbits_LocalSum
import Definitions.hex_79.hex_c8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianFormDiagonalizesOverFieldStatement
import Mathlib
import Definitions.hex_75.hex_94.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianDiagonalizeOverReducedTensor
import Definitions.hex_96.hex_3c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsNormOneUnitShiftStatement
import Definitions.hex_b2.hex_19.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsTraceFormGramMatrixInBasisStatement
import Definitions.hex_da.hex_21.Def_CompanionTheory_AutomorphicTheory_ThetaDilations_HfSubSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open CompanionTheory CompanionTheory.PlacePermOperatorBicommutantSpan
variable {S : Type} [CommRing S] {s : S →+* S} {M n : ℕ} {J : Matrix (Fin M) (Fin M) S}

theorem CompanionTheory.PlacePermOperatorBicommutantSpan.act_rm (k : Matrix (Fin M) (Fin M) S) (X : Fin n → Fin M → S) (g : Matrix (Fin n) (Fin n) S) (a : Fin n) :
    k *ᵥ (fun i => ∑ c, X c i * g c a) = fun i => ∑ c, (k *ᵥ X c) i * g c a := by sorry
