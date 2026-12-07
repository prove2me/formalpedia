-- Prove2me | Theorems.hex_fc.hex_bf.Thm_PositivityTheory_Mix_pure_tensor_estimates_holds
-- name    : PositivityTheory.Mix.pure_tensor_estimates_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:20:10.549183+00:00
-- url     : https://prove2.me/theorems/fcbfcdbc-7dab-5a29-83c5-fd73d5584d3b
-- title:
--   Mix: pure tensor estimates holds
-- statement:
--   The Mix construction uses the pure tensor estimates holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/MCPure.lean#L111-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/MCPure.lean#L111-L150

import Definitions.hex_a4.hex_eb.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PureSt
import Definitions.hex_70.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdeleCongruenceUnitCriterion
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_20.hex_91.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsNhdsInvariant
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_b5.hex_e8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MCPure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Mix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.KCo
variable {F : Type} [Field F] [NumberField F] {ψ : AddChar (AF F) ℂ} {κ : Type} [Fintype κ]

theorem PositivityTheory.Mix.pure_tensor_estimates_holds : PureSt := by sorry
