-- Prove2me | Theorems.hex_f6.hex_af.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_mulSupport_mp_finite
-- name    : GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.mulSupport_mp_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:21.514482+00:00
-- url     : https://prove2.me/theorems/f6af6735-43e2-5ddb-8427-77085504f0a6
-- title:
--   Rankin Selberg Euler Product: mul Support mp finite
-- statement:
--   The Rankin Selberg Euler Product construction uses the mul Support mp finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProductPartial.lean#L98-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProductPartial.lean#L98-L104

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ca.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProductPartial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergEulerProduct

theorem GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.mulSupport_mp_finite (b : Afˣ) (z : ℂ) :
    (Function.mulSupport fun v : Pl => mp (lf v b) z).Finite := by sorry
