-- Prove2me | Theorems.hex_fd.hex_fc.Thm_Formalism_MainNotions_G_GLWeightTheory_sl2_string_nonvanishing
-- name    : Formalism.MainNotions.G.GLWeightTheory.sl2_string_nonvanishing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:32:31.265734+00:00
-- url     : https://prove2.me/theorems/fdfcf4e5-0935-5bbb-a4bd-04866a2f4d6e
-- title:
--   GLWeight Theory: sl2 string nonvanishing
-- statement:
--   The GLWeight Theory construction uses the sl2 string nonvanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/TraceProjectionIsInvProj.lean#L13-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/TraceProjectionIsInvProj.lean#L13-L104

import Definitions.hex_ed.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DeltaIntegralEnvelopingStable
import Definitions.hex_af.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_TraceProjectionIsInvProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
attribute [local instance 100] LieRing.ofAssociativeRing

theorem Formalism.MainNotions.G.GLWeightTheory.sl2_string_nonvanishing {n : ℕ} {K W : Type*} [Field K] [CharZero K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {ρ : GLOps n K W}
    (hρ : ∀ a b c d, ρ a b * ρ c d - ρ c d * ρ a b = (if b = c then ρ a d else 0) - (if d = a then ρ c b else 0))
    {a c : Fin n} (hac : a ≠ c) {y : W} (hy : y ≠ 0) {nu : Fin n → ℤ} (hnu : y ∈ weightSp ρ nu)
    (he : ρ a c y = 0) :
    ∃ m : ℕ, nu a - nu c = (m : ℤ) ∧ ((ρ c a) ^ m) y ≠ 0 ∧ ((ρ c a) ^ (m + 1)) y = 0 := by sorry
