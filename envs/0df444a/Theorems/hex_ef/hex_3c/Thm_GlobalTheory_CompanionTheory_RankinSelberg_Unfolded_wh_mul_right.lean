-- Prove2me | Theorems.hex_ef.hex_3c.Thm_GlobalTheory_CompanionTheory_RankinSelberg_Unfolded_wh_mul_right
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.Unfolded.wh_mul_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:41.289482+00:00
-- url     : https://prove2.me/theorems/ef3c365d-6dfd-57f2-a1b4-ed4bde11859a
-- title:
--   Unfolded: wh mul right
-- statement:
--   The Unfolded construction uses the wh mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProduct.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProduct.lean#L29-L35

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_b8.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProduct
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.Unfolded
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.RankinSelberg.Unfolded.wh_mul_right {φ : G2 → ℂ} {r : G2} {u : ℂ} (h : ∀ g, φ (g * r) = u * φ g) (g : G2) :
    Wh φ (g * r) = u * Wh φ g := by sorry
