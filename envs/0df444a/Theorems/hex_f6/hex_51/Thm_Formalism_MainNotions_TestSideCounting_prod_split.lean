-- Prove2me | Theorems.hex_f6.hex_51.Thm_Formalism_MainNotions_TestSideCounting_prod_split
-- name    : Formalism.MainNotions.TestSideCounting.prod_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T14:36:43.255763+00:00
-- url     : https://prove2.me/theorems/f65157a4-c04e-5075-90a3-70193c425738
-- title:
--   Test Side Counting: prod split
-- statement:
--   The Test Side Counting construction uses the prod split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FilterOfSupported.lean#L86-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FilterOfSupported.lean#L86-L91

import Definitions.hex_42.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_CloudBStepOfRho
import Definitions.hex_13.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FilterOfSupported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {S : Type} [Fintype S] [DecidableEq S] {k n : ℕ}

theorem Formalism.MainNotions.TestSideCounting.prod_split (A : Finset S) (F : S → MvPolynomial (Fin k × Fin n) K) :
    ∏ s, blockEmb K s (F s) =
      (∏ s, blockEmb K s (if s ∈ A then F s else 1)) * ∏ s, blockEmb K s (if s ∈ A then 1 else F s) := by sorry
