-- Prove2me | Theorems.hex_e9.hex_b9.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_q_ge
-- name    : Formalism.MainNotions.G.GLWeightTheory.asm_q_ge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:16:36.034487+00:00
-- url     : https://prove2.me/theorems/e9b91bb4-3eac-4450-96df-e209ef201694
-- title:
--   GLWeight Theory: asm q ge
-- statement:
--   The GLWeight Theory construction uses the asm q ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L69-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean#L69-L77

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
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

theorem Formalism.MainNotions.G.GLWeightTheory.asm_q_ge {p : ℕ} [Fact p.Prime] {σ : Type*} [Fintype σ] (f : σ → ℕ → ℚ)
    (hf : ∀ k, Dec p (1 / 4) 0 (f k)) (j : σ → ℕ) :
    PadicGe p (∏ k, mah (f k) (j k)) (((∑ k, j k : ℕ) : ℝ) / 4) := by sorry
