-- Prove2me | Theorems.hex_fa.hex_4b.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_w_inv
-- name    : GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.w_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:13.031907+00:00
-- url     : https://prove2.me/theorems/fa4b985b-18a4-5ad2-90e5-5cfd76207b50
-- title:
--   Rankin Selberg Euler Product: w inv
-- statement:
--   The Rankin Selberg Euler Product construction uses the w inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProductPartial.lean#L128-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProductPartial.lean#L128-L133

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
variable {N : ℕ} {ω : HeckeCharacter ℚ} {W : G2 → ℂ} {μ₁ μ₂ : ∀ v : Pl, (Qv v)ˣ →* ℂˣ}
  {φ₀ : ∀ v : Pl, (Fin 2 → Qv v) → ℂ}

theorem GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.w_inv (hB : B0) (hM : M0) (hm : Mod N ω W μ₁ μ₂ φ₀) {v : Pl} (hv : ¬ pOf v ∣ N)
    {x : GL (Fin 2) (Qv v)} (hx : x ∈ integralGL (Qv v) 2) (g : GL (Fin 2) (Qv v)) :
    W2 (localAdelicChar ℚ v) (μ₁ v) (μ₂ v) (φ₀ v) (g * x) = W2 (localAdelicChar ℚ v) (μ₁ v) (μ₂ v) (φ₀ v) g := by sorry
