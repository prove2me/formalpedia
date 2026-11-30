-- Prove2me | Theorems.hex_f3.hex_b7.Thm_KStar_IdealCounting_classNumber_le_card_ideals
-- name    : KStar.IdealCounting.classNumber_le_card_ideals
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:10:46.337253+00:00
-- url     : https://prove2.me/theorems/f3b7de73-0768-440b-a4aa-d37f3572c4d3
-- title:
--   Ideal Counting: class Number le card ideals
-- statement:
--   The Ideal Counting construction uses the class Number le card ideals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealCounting/ClassC.lean#L43-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealCounting/ClassC.lean#L43-L61

import Definitions.hex_08.hex_f8.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealCounting_ClassA
import Definitions.hex_c2.hex_c5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealCounting_ClassB
import Definitions.hex_1d.hex_90.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealCounting_ClassC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.IdealCounting
open NumberField

theorem KStar.IdealCounting.classNumber_le_card_ideals (K : Type*) [Field K] [NumberField K] :
    classNumber K ≤
      Nat.card {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ Ideal.absNorm I ≤ ⌊√|(discr K : ℝ)|⌋₊} := by sorry
