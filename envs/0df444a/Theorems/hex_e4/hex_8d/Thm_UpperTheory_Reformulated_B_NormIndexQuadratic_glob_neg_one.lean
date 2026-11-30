-- Prove2me | Theorems.hex_e4.hex_8d.Thm_UpperTheory_Reformulated_B_NormIndexQuadratic_glob_neg_one
-- name    : UpperTheory.Reformulated.B.NormIndexQuadratic.glob_neg_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:24.926337+00:00
-- url     : https://prove2.me/theorems/e48dbdf2-bdc9-49dd-a0d5-86106d8a3eb2
-- title:
--   Norm Index Quadratic: glob neg one
-- statement:
--   The Norm Index Quadratic construction uses the glob neg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormIndexQuadratic.lean#L1735-L1749
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormIndexQuadratic.lean#L1735-L1749

import Mathlib
import Definitions.hex_b8.hex_c8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormIndexQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.NormIndexQuadratic.glob_neg_one :
    ∀ {F : Type} [inst : Field F] [inst_1 : NumberField F] {Δ d : F},
      Δ ≠ (0 : F) →
        (∀ (v : UpperTheory.Reformulated.B.NormIndexQuadratic.Pl F),
            ∃ (a : UpperTheory.Reformulated.B.NormIndexQuadratic.Kv v) (b : UpperTheory.Reformulated.B.NormIndexQuadratic.Kv v),
              (-1 : UpperTheory.Reformulated.B.NormIndexQuadratic.Kv v) =
                a ^ (2 : ℕ) - (UpperTheory.Reformulated.B.NormIndexQuadratic.cv v : F → UpperTheory.Reformulated.B.NormIndexQuadratic.Kv v) Δ * b ^ (2 : ℕ)) →
          ∀ (σ₀ : F →+* ℝ),
            (∀ (σ : F →+* ℝ), (σ : F → ℝ) d < (0 : ℝ)) →
              ∃ (p₀ : F) (p₁ : F) (q₀ : F) (q₁ : F),
                p₀ ^ (2 : ℕ) + d * p₁ ^ (2 : ℕ) - Δ * (q₀ ^ (2 : ℕ) + d * q₁ ^ (2 : ℕ)) = (-1 : F) ∧ p₀ * p₁ = Δ * q₀ * q₁ := by sorry
