-- Prove2me | Theorems.hex_fd.hex_fe.Thm_Formalism_MainNotions_G_Joints_expFact_ne_zero
-- name    : Formalism.MainNotions.G.Joints.expFact_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:44:13.997407+00:00
-- url     : https://prove2.me/theorems/fdfe2790-d008-533e-91c5-ca8ce18c2019
-- title:
--   Joints: exp Fact ne zero
-- statement:
--   The Joints construction uses the exp Fact ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1503-L1505
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1503-L1505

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
variable {K : Type*} [Field K] {σ : Type*}

theorem Formalism.MainNotions.G.Joints.expFact_ne_zero (m : σ →₀ ℕ) : expFact m ≠ 0 := by sorry
