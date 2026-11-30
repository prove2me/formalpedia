-- Prove2me | Theorems.hex_fe.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpFibreSemilocal_proof_241ad1aa6e7f
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpFibreSemilocal_proof_241ad1aa6e7f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:23:37.85084+00:00
-- url     : https://prove2.me/theorems/feb68e8d-f43a-5578-b8df-f2d6cbb929e5
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Fibre Semilocal proof 241ad1aa6e7f: P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Fibre Semilocal proof 241ad1aa6e7f
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Fibre Semilocal proof 241ad1aa6e7f construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Fibre Semilocal proof 241ad1aa6e7f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpFibreSemilocal.lean#L24-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpFibreSemilocal.lean#L24-L101

import Mathlib
import Definitions.hex_a1.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpFibreSemilocalCut
import Definitions.hex_33.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyDimensionInequality
import Definitions.hex_e5.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpFibreSemilocal
import Theorems.hex_7d.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpDecomposition_proof_b4e6cb9e488f
import Theorems.hex_f3.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpModel_proof_fb0e574579b4
import Theorems.hex_1d.hex_63.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimensionInequalityOneGenerator_proof_93f0813fac2e
import Theorems.hex_4a.hex_84.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimensionInequality_proof_859d4d5804d4
import Theorems.hex_41.hex_40.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultAtPrimeAtMinimal_proof_af70a5a37a53
import Theorems.hex_8f.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PolynomialDimensionInequality_proof_89ba4b9d3891
import Theorems.hex_e8.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PolynomialPrimeOverZeroHeight_proof_17c289546d57
import Theorems.hex_9e.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_QuotientHeightAddOne_proof_4b05c001e684
import Theorems.hex_70.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ReesAlgebraDim_proof_1bf2fe786d2b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
set_option maxHeartbeats 2000000

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpFibreSemilocal_proof_241ad1aa6e7f (ha : HomLocRingLocal.Statement.{u})
    (hb : DivCycleHomLoc.Statement.{u}) (hiso : BlowUpLocRingIso.Statement.{u})
    (hfin : BlowUpOverLocFinite.Statement.{u}) (hmax : BlowUpOverLocMax.Statement.{u}) :
    BlowUpFibreSemilocal.Statement.{u} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«BlowUpFibreSemilocal».«proof» := P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpFibreSemilocal_proof_241ad1aa6e7f
