-- Prove2me | Theorems.hex_f1.hex_4d.Thm_UpperTheory_Reformulated_B_Qk65_measurable_of_separating_functionals
-- name    : UpperTheory.Reformulated.B.Qk65.measurable_of_separating_functionals
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:00:59.846745+00:00
-- url     : https://prove2.me/theorems/f14d8969-193a-4d08-8755-5c552d9c92e5
-- title:
--   Qk65: measurable of separating functionals
-- statement:
--   The Qk65 construction uses the measurable of separating functionals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MeasurableOfSeparatingFunctionals.lean#L3-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MeasurableOfSeparatingFunctionals.lean#L3-L23

import Mathlib
import Definitions.hex_c9.hex_5c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MeasurableOfSeparatingFunctionals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qk65.measurable_of_separating_functionals :
    ∀ {G V ι : Type} [inst : MeasurableSpace G] [inst_1 : AddCommGroup V] [inst_2 : _root_.Module ℂ V]
    [FiniteDimensional ℂ V] (l : ι → V →ₗ[ℂ] ℂ),
    (∀ (a : V), (∀ (y : ι), (l y : V → ℂ) a = (0 : ℂ)) → a = (0 : V)) →
      ∀ (T : G → V),
        (∀ (y : ι), Measurable fun (g : G) ↦ (l y : V → ℂ) (T g)) →
          ∀ (L : V →ₗ[ℂ] ℂ), Measurable fun (g : G) ↦ (L : V → ℂ) (T g) := by sorry
