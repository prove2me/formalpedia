-- Prove2me | Theorems.hex_df.hex_28.Thm_UpperTheory_Reformulated_B_CoproductAdjoin_coprod_adjoin
-- name    : UpperTheory.Reformulated.B.CoproductAdjoin.coprod_adjoin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:20:50.272046+00:00
-- url     : https://prove2.me/theorems/df28c73f-be1e-4e0d-b6b4-8cf288e5000d
-- title:
--   Coproduct Adjoin: coprod adjoin
-- statement:
--   The Coproduct Adjoin construction uses the coprod adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CoproductAdjoin.lean#L13-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CoproductAdjoin.lean#L13-L50

import Mathlib
import Definitions.hex_ec.hex_b1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoproductAdjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.CoproductAdjoin.coprod_adjoin :
    ∀ {G : Type} [inst : Mul G] (S : Set (G → ℂ)),
    (∀ p ∈ S,
        ∃ (m : ℕ) (a : Fin m → G → ℂ) (b : Fin m → G → ℂ),
          (∀ (i : Fin m), a i ∈ Algebra.adjoin ℂ S ∧ b i ∈ Algebra.adjoin ℂ S) ∧
            ∀ (x k : G), p (x * k) = ∑ i : Fin m, a i x * b i k) →
      ∀ p ∈ Algebra.adjoin ℂ S,
        ∃ (m : ℕ) (a : Fin m → G → ℂ) (b : Fin m → G → ℂ),
          (∀ (i : Fin m), a i ∈ Algebra.adjoin ℂ S ∧ b i ∈ Algebra.adjoin ℂ S) ∧
            ∀ (x k : G), p (x * k) = ∑ i : Fin m, a i x * b i k := by sorry
