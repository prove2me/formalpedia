-- Prove2me | Theorems.hex_f0.hex_c5.Thm_Ad3_SchwartzSpaceL2_PFe_sum_pure_tensors_whittaker
-- name    : Ad3.SchwartzSpaceL2.PFe.sum_pure_tensors_whittaker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:45.530702+00:00
-- url     : https://prove2.me/theorems/f0c55893-bac3-5452-8a84-0997ff0e7dab
-- title:
--   PFe: sum pure tensors whittaker
-- statement:
--   The PFe construction uses the sum pure tensors whittaker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/CharacterInverseIdentitySecond.lean#L161-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/CharacterInverseIdentitySecond.lean#L161-L173

import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_e1.hex_b8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_CharacterInverseIdentitySecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
set_option linter.unusedSectionVars false
open Ad3 Ad3.SchwartzSpaceL2 Ad3.SchwartzSpaceL2.PFe
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem Ad3.SchwartzSpaceL2.PFe.sum_pure_tensors_whittaker (hLin : SLin) {ψ : AddChar F Circle} (hψ : IsStd ψ) {μ₁ μ₂ : Fˣ →* ℂˣ} (h₁ : IsUnit1 μ₁)
    (h₂ : IsUnit1 μ₂) {n : ℕ} {f g : Fin n → F → ℂ} (hfg : ∀ i, f i ∈ schwartzBruhat F ∧ g i ∈ schwartzBruhat F)
    (t : Finset (Fin n)) :
    (∑ i ∈ t, pt (f i) (g i)) ∈ GodementSectionLocal.schwartzBruhat2 F ∧
      W2 ψ μ₁ μ₂ (∑ i ∈ t, pt (f i) (g i)) = ∑ i ∈ t, W2 ψ μ₁ μ₂ (pt (f i) (g i)) := by sorry
