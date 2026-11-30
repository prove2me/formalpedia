-- Prove2me | Theorems.hex_e6.hex_c9.Thm_UpperTheory_Reformulated_B_Qk5_dz_exists_prime
-- name    : UpperTheory.Reformulated.B.Qk5.dz_exists_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:50.272147+00:00
-- url     : https://prove2.me/theorems/e6c94361-ba3b-5d96-8a4b-15a5237df203
-- title:
--   Qk5: dz exists prime
-- statement:
--   The Qk5 construction uses the dz exists prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DzExistsPrimeAlt.lean#L3-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DzExistsPrimeAlt.lean#L3-L24

import Mathlib
import Definitions.hex_54.hex_04.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DzExistsPrimeAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qk5.dz_exists_prime :
    ∀ {F : Type} [inst : Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (n : ℕ),
    n ≠ (0 : ℕ) →
      (↑n : NumberField.RingOfIntegers F) ∈ v.asIdeal →
        ∃ (p : ℕ), Nat.Prime p ∧ p ∣ n ∧ (↑p : NumberField.RingOfIntegers F) ∈ v.asIdeal := by sorry
