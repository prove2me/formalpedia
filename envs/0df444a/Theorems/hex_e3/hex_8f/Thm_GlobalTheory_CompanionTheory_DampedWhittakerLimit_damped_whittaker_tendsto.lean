-- Prove2me | Theorems.hex_e3.hex_8f.Thm_GlobalTheory_CompanionTheory_DampedWhittakerLimit_damped_whittaker_tendsto
-- name    : GlobalTheory.CompanionTheory.DampedWhittakerLimit.damped_whittaker_tendsto
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:30:15.000512+00:00
-- url     : https://prove2.me/theorems/e38f5568-9f7e-519d-8763-068f416ef81e
-- title:
--   Damped Whittaker Limit: damped whittaker tendsto
-- statement:
--   The Damped Whittaker Limit construction uses the damped whittaker tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DampedWhittakerLimitAsTwistVanishes.lean#L166-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DampedWhittakerLimitAsTwistVanishes.lean#L166-L185

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_54.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGaugeBound
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_82.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DampedWhittakerLimitAsTwistVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel

theorem GlobalTheory.CompanionTheory.DampedWhittakerLimit.damped_whittaker_tendsto : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle), IsStd ψ →
    ∀ ν : Fˣ →* ℂˣ, IsUnit1 ν → ∀ (ν' : ℕ → Fˣ →* ℂˣ) (δ : ℕ → ℝ),
    (∀ n a, ((ν' n a : ℂˣ) : ℂ) = ((ν a : ℂˣ) : ℂ) * mp a (δ n)) → Filter.Tendsto δ Filter.atTop (nhds 0) →
    ∀ φ₀ ∈ GodementSectionLocal.schwartzBruhat2 F, ∀ g : GL (Fin 2) F,
      Filter.Tendsto (fun n => W2 ψ (ν' n) (ν' n)⁻¹ φ₀ g) Filter.atTop (nhds (W2 ψ ν ν⁻¹ φ₀ g)) := by sorry
