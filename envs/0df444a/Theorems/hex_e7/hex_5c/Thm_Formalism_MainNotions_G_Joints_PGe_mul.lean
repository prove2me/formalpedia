-- Prove2me | Theorems.hex_e7.hex_5c.Thm_Formalism_MainNotions_G_Joints_PGe_mul
-- name    : Formalism.MainNotions.G.Joints.PGe_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:25:41.61414+00:00
-- url     : https://prove2.me/theorems/e75cd0f2-403e-40a7-8ff5-94ef278b8034
-- title:
--   Joints: PGe mul
-- statement:
--   The Joints construction uses the PGe mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L902-L906
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L902-L906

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

theorem Formalism.MainNotions.G.Joints.PGe_mul {j k : ℤ} {H G : MvPolynomial σ (LaurentPolynomial B)} (hH : PGe j H) (hG : PGe k G) :
    PGe (j + k) (H * G) := by sorry
