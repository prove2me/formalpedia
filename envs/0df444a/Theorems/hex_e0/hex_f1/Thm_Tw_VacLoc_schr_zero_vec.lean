-- Prove2me | Theorems.hex_e0.hex_f1.Thm_Tw_VacLoc_schr_zero_vec
-- name    : Tw.VacLoc.schr_zero_vec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:18:34.727643+00:00
-- url     : https://prove2.me/theorems/e0f1612e-ae35-5a82-807b-21aa2abdef0d
-- title:
--   Vac Loc: schr zero vec
-- statement:
--   The Vac Loc construction uses the schr zero vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/TwistedSums/ExistsSchroedingerEigenvectorCompactCocycle.lean#L106-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/TwistedSums/ExistsSchroedingerEigenvectorCompactCocycle.lean#L106-L107

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_0b.hex_ad.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_IsLocallyConstantHeisenbergLatticeVacuumFunction
import Definitions.hex_ca.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplittingSplitOm
import Definitions.hex_8c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCharacterCocycleTrivialNearZeroStatement
import Definitions.hex_6f.hex_6e.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_ExistsSubgroupSymplecticAnnihilatorLocalField
import Definitions.hex_8f.hex_51.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_ExistsSchwartzBruhatSchroedingerFixedLocalField
import Definitions.hex_97.hex_62.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_SchroedingerMemSchwartzBruhatFinitePlace
import Definitions.hex_d2.hex_41.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_ExistsSchroedingerEigenvectorCompactCocycle
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open IsDedekindDomain NumberField MeasureTheory Matrix
open Classical
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model HasExp SplitsFully Chars)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped GlobalTheory.VacAny
open Tw Tw.VacLoc
open _root_.GlobalTheory
open GlobalTheory.WeilM
variable {R : Type} [CommRing R] [Invertible (2 : R)] (ψ : AddChar R ℂ) {κ : Type} [Fintype κ]

theorem Tw.VacLoc.schr_zero_vec (φ : (κ → R) → ℂ) : schr ψ 0 φ = φ := by sorry
