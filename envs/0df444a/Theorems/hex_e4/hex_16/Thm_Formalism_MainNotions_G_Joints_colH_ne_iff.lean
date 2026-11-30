-- Prove2me | Theorems.hex_e4.hex_16.Thm_Formalism_MainNotions_G_Joints_colH_ne_iff
-- name    : Formalism.MainNotions.G.Joints.colH_ne_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:43:37.584747+00:00
-- url     : https://prove2.me/theorems/e4162b5c-9419-5d76-b738-994f83519ebd
-- title:
--   Joints: col H ne iff
-- statement:
--   The Joints construction uses the col H ne iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L493-L504
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L493-L504

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.colH_ne_iff {n : ℕ} {nu mu : Fin n → ℤ} (h : ∀ a, nu a ≤ mu a) (c : ℤ) :
    colH nu c ≠ colH mu c ↔ ∃ a, nu a < c ∧ c ≤ mu a := by sorry
