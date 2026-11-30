-- Prove2me | Theorems.hex_ec.hex_d0.Thm_P2M_UpperTheory_V_abelian__mu_dvd_1ce027093608
-- name    : P2M_UpperTheory_V_abelian__mu_dvd_1ce027093608
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:41:26.95013+00:00
-- url     : https://prove2.me/theorems/ecd0615b-67a1-54d1-9237-43c38c29cf02
-- title:
--   P2 M Upper Theory V abelian  mu dvd 1ce027093608: P2 M Upper Theory V abelian  mu dvd 1ce027093608
-- statement:
--   The P2 M Upper Theory V abelian  mu dvd 1ce027093608 construction uses the P2 M Upper Theory V abelian  mu dvd 1ce027093608 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/MuDvd.lean#L7-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/MuDvd.lean#L7-L78

import Definitions.hex_3f.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_IsCharOneOfSubsingleton
import Definitions.hex_8c.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_MuDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries IsLocalRing UpperTheory.V.abelian₂
open IsDiscreteValuationRing (addVal)
open scoped Pointwise TensorProduct Topology

theorem P2M_UpperTheory_V_abelian__mu_dvd_1ce027093608 :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ → ∀ f : O⟦X⟧,
      (∀ m : ℕ, (m : ℕ∞) ≤ mu f ↔ C ϖ ^ m ∣ f) ∧ (mu f = 0 ↔ map (residue O) f ≠ 0) ∧
        (mu f = 0 → lam f = (map (residue O) f).order.toNat) ∧
        ∀ m : ℕ, mu (C ϖ ^ m * f) = m + mu f ∧ lam (C ϖ ^ m * f) = lam f := by sorry

alias «UpperTheory».«V».«abelian₂».«mu_dvd» := P2M_UpperTheory_V_abelian__mu_dvd_1ce027093608
