-- Prove2me | Theorems.hex_f7.hex_e1.Thm_GlobalTheory_CompanionTheory_RankinSelberg_tri_reorder
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.tri_reorder
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:39.006617+00:00
-- url     : https://prove2.me/theorems/f7e1448d-6d00-5914-92a9-d86fd47ece3d
-- title:
--   Rankin Selberg: tri reorder
-- statement:
--   The Rankin Selberg construction uses the tri reorder property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFunctionalEquation.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFunctionalEquation.lean#L55-L66

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_02.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFunctionalEquation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R
open scoped ValuativeRel ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RankinSelberg.tri_reorder (ψ : AddChar F Circle) (ν c : Fˣ →* ℂˣ) (s : ℂ) (φ₁ Ψ φ₃ : (Fin 2 → F) → ℂ)
    (hint : Integrable (triI ν c s φ₁ Ψ φ₃) ((m2 ψ).prod ((m2 ψ).prod (m2 ψ)))) :
    ∫ p, triI ν c s φ₁ Ψ φ₃ p ∂((m2 ψ).prod ((m2 ψ).prod (m2 ψ))) =
      ∫ q : (Fin 2 → F) × (Fin 2 → F), φ₁ q.1 * conj (φ₃ q.2) * ∫ r, Ψ r * Kr ν c s q.1 r q.2 ∂m2 ψ
        ∂((m2 ψ).prod (m2 ψ)) := by sorry
