-- Prove2me | Theorems.hex_e1.hex_33.Thm_Formalism_MainNotions_G_Joints_proj_exponent_le
-- name    : Formalism.MainNotions.G.Joints.proj_exponent_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:50:38.546471+00:00
-- url     : https://prove2.me/theorems/e133e1c5-d512-5715-ad46-476414971b50
-- title:
--   Joints: proj exponent le
-- statement:
--   The Joints construction uses the proj exponent le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1608-L1618
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1608-L1618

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

theorem Formalism.MainNotions.G.Joints.proj_exponent_le (p r dS : ℕ) :
    ((N0 r * Nat.log p (2 * dS + r - 1) : ℕ) : ℝ) ≤ ((r.choose 2 : ℕ) : ℝ) * Real.logb p (2 * (dS : ℝ) + r) := by sorry
