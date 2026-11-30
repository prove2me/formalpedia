-- Prove2me | Theorems.hex_f8.hex_04.Thm_UpperTheory_Reformulated_B_SpanOfVariable_span_X
-- name    : UpperTheory.Reformulated.B.SpanOfVariable.span_X
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:58.466584+00:00
-- url     : https://prove2.me/theorems/f804c067-feda-4e58-aaeb-9bb00051535f
-- title:
--   Span Of Variable: span X
-- statement:
--   The Span Of Variable construction uses the span X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SpanOfVariable.lean#L3-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SpanOfVariable.lean#L3-L43

import Mathlib
import Definitions.hex_34.hex_3c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpanOfVariable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.SpanOfVariable.span_X :
    ∀ {O σ : Type} [inst : CommRing O] (I : Ideal (MvPowerSeries σ O))
    (s : Finset σ),
    (∀ i ∈ s, MvPowerSeries.X i ∈ I) →
      ∀ (f : MvPowerSeries σ O),
        (∀ (n : σ →₀ ℕ),
            (∀ i ∈ s, (n : σ → ℕ) i = (0 : ℕ)) → (MvPowerSeries.coeff n : MvPowerSeries σ O → O) f = (0 : O)) →
          f ∈ I := by sorry
