-- Prove2me | Theorems.hex_f0.hex_fd.Thm_Formalism_MainNotions_TestSideCounting_slice_mul_left
-- name    : Formalism.MainNotions.TestSideCounting.slice_mul_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T14:36:57.247211+00:00
-- url     : https://prove2.me/theorems/f0fdc14b-fed4-55a9-be31-f4d125830c78
-- title:
--   Test Side Counting: slice mul left
-- statement:
--   The Test Side Counting construction uses the slice mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FilterOfSupported.lean#L35-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FilterOfSupported.lean#L35-L49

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
variable {K : Type} [Field K] {S τ : Type} [DecidableEq S] (A : Finset S)

theorem Formalism.MainNotions.TestSideCounting.slice_mul_left (γ : MvPolynomial (S × τ) K →ₗ[K] K) (P R : MvPolynomial (S × τ) K)
    (hP : P ∈ supported K {v : S × τ | v.1 ∈ A}) : slice A γ (P * R) = P * slice A γ R := by sorry
