-- Prove2me | Theorems.hex_f2.hex_b5.Thm_GlobalTheory_CompanionTheory_NewformLiftConductor_lf_fs
-- name    : GlobalTheory.CompanionTheory.NewformLiftConductor.lf_fs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:00.221856+00:00
-- url     : https://prove2.me/theorems/f2b5215a-9111-5df7-bcf9-9f9284ea3dfa
-- title:
--   Newform Lift Conductor: lf fs
-- statement:
--   The Newform Lift Conductor construction uses the lf fs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftConductor.lean#L55-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftConductor.lean#L55-L55

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ba.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftConductor
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_0a.hex_c8.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle_of_ne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftConductor
open Ad3 Ad3.R
open IdeleGroup (finiteUnitsSingle finiteComponent ofFinite prodEquiv diagonal finiteComponent_finiteUnitsSingle finiteComponent_finiteUnitsSingle_of_ne ofFinite_finiteUnitsSingle)

theorem GlobalTheory.CompanionTheory.NewformLiftConductor.lf_fs (v : Pl) (a : (Qv v)ˣ) : lf v (fs v a) = a := by sorry
