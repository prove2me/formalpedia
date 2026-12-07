-- Prove2me | Theorems.hex_ea.hex_5b.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_realPart_diag
-- name    : GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.realPart_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:34.332592+00:00
-- url     : https://prove2.me/theorems/ea5b79cd-ba58-5150-ad06-b74a8121c9f1
-- title:
--   Rankin Selberg Euler Product: real Part diag
-- statement:
--   The Rankin Selberg Euler Product construction uses the real Part diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProductPartial.lean#L56-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProductPartial.lean#L56-L68

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ca.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProductPartial
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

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

theorem GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.realPart_diag (a : (InfiniteAdeleRing ℚ)ˣ) (b b' : Afˣ) :
    realPart (dg2 ((IdeleGroup.prodEquiv ℚ).symm (a, b)) 1) =
      realPart (dg2 ((IdeleGroup.prodEquiv ℚ).symm (a, b')) 1) := by sorry
