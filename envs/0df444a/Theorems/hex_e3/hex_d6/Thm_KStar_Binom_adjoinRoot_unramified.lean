-- Prove2me | Theorems.hex_e3.hex_d6.Thm_KStar_Binom_adjoinRoot_unramified
-- name    : KStar.Binom.adjoinRoot_unramified
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:48:13.403611+00:00
-- url     : https://prove2.me/theorems/e3d6a304-7d22-4dc0-ac67-62cbe0817153
-- title:
--   Binom: adjoin Root unramified
-- statement:
--   The Binom construction uses the adjoin Root unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/AdditiveValuation/UnramExtY.lean#L11-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/AdditiveValuation/UnramExtY.lean#L11-L55

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_AdditiveValuation_UnramExtY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Binom
open IsLocalRing Polynomial
universe u
variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

theorem KStar.Binom.adjoinRoot_unramified (hϖ : Irreducible ϖ) {f : O[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (residue O))) :
    ∃ (_ : IsDomain (AdjoinRoot f)) (_ : IsDiscreteValuationRing (AdjoinRoot f)),
      Irreducible (algebraMap O (AdjoinRoot f) ϖ) ∧
        Nat.card (ResidueField (AdjoinRoot f)) = Nat.card (ResidueField O) ^ f.natDegree := by sorry
