-- Prove2me | Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_SmallSec_main
-- name    : GlobalTheory.CompanionTheory.SmallSec.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:12:43.3046+00:00
-- url     : https://prove2.me/theorems/dec488cb-a989-541c-a5d1-fdf1208721c0
-- title:
--   Small Sec: main
-- statement:
--   The Small Sec construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWhittakerSupportedNearOne.lean#L65-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWhittakerSupportedNearOne.lean#L65-L105

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_82.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecSet
import Definitions.hex_27.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTrivialOnPrincipal
import Definitions.hex_7a.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusEqOneOfSubOneMemValBallPos
import Definitions.hex_20.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IndicatorIsLocallyConstant
import Definitions.hex_0a.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneSubInvMemIff
import Definitions.hex_ba.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VolumesNeZero
import Definitions.hex_57.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantOfIsStd
import Definitions.hex_f6.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PFTSecFunOfNotMem
import Definitions.hex_c5.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusOfSubOne
import Definitions.hex_b8.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemCongruenceSubgroupOfEntries
import Definitions.hex_4b.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWhittakerSupportedNearOne
import Theorems.hex_05.hex_6b.Thm_GlobalTheory_CompanionTheory_KTwoWhittakerSubgroup_main
import Theorems.hex_47.hex_60.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_main
import Theorems.hex_be.hex_ad.Thm_GlobalTheory_CompanionTheory_SintSec_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.SmallSec
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallSec

theorem GlobalTheory.CompanionTheory.SmallSec.main : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
  (ψ : AddChar F Circle), IsStd ψ → ∀ ν : Fˣ →* ℂˣ, IsUnit1 ν → ∀ U ∈ 𝓝 (1 : GL (Fin 2) F),
  ∃ W ∈ LFS.VF ψ (V2 ψ ν ν⁻¹), ∃ (S : Set (GL (Fin 2) F)) (C₁ : ℂ), IsOpen S ∧ (1 : GL (Fin 2) F) ∈ S ∧ S ⊆ U ∧ S ⊆ GL2LocalData.K2 F ∧ C₁ ≠ 0 ∧
    (∀ h, W (GL2LocalData.em h) ≠ 0 → ∃ x, ∃ u ∈ S, h = uni2 x * u) ∧
    ∀ x, ∀ u ∈ S, W (GL2LocalData.em (uni2 x * u)) = (ψ x : ℂ) * C₁ := by sorry
