-- Prove2me | Theorems.hex_e4.hex_1a.Thm_Formalism_MainNotions_G_Joints_PGe_X
-- name    : Formalism.MainNotions.G.Joints.PGe_X
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:32:49.711345+00:00
-- url     : https://prove2.me/theorems/e41ad26c-00a5-520c-a924-633151c019ef
-- title:
--   Joints: PGe X
-- statement:
--   The Joints construction uses the PGe X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L914-L917
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L914-L917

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
variable {B : Type*} [CommRing B]
variable {σ : Type*}

theorem Formalism.MainNotions.G.Joints.PGe_X (v : σ) : PGe 0 (X v : MvPolynomial σ (LaurentPolynomial B)) := by sorry
