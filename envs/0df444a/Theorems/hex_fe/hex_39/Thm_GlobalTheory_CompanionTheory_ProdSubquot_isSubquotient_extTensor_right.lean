-- Prove2me | Theorems.hex_fe.hex_39.Thm_GlobalTheory_CompanionTheory_ProdSubquot_isSubquotient_extTensor_right
-- name    : GlobalTheory.CompanionTheory.ProdSubquot.isSubquotient_extTensor_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:02:32.875515+00:00
-- url     : https://prove2.me/theorems/fe397d33-a0d3-5c81-ad52-e59da8b65898
-- title:
--   Prod Subquot: is Subquotient ext Tensor right
-- statement:
--   The Prod Subquot construction uses the is Subquotient ext Tensor right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSubquotientExtTensorRight.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSubquotientExtTensorRight.lean#L28-L38

import Mathlib
import Definitions.hex_65.hex_96.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_PrinSeriesWord
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_2d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesSubquotient
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_cc.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSubquotientExtTensorRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.SmGL.Exponents
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ProdSubquot
open TensorProduct
variable {G H V V' W W' : Type} [Group G] [Group H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

theorem GlobalTheory.CompanionTheory.ProdSubquot.isSubquotient_extTensor_right {ρ : Representation ℂ H W} {ρ' : Representation ℂ H W'}
    (A : Representation ℂ G V) (h : IsSubquotient ρ ρ') :
    IsSubquotient (extTensor A ρ) (extTensor A ρ') := by sorry
