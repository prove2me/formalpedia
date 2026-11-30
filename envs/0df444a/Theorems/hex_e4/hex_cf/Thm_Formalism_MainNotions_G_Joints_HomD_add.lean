-- Prove2me | Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
-- name    : Formalism.MainNotions.G.Joints.HomD.add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:04:15.992208+00:00
-- url     : https://prove2.me/theorems/e4cf054b-72b5-4681-9ed5-ed33014e54b8
-- title:
--   Hom D: add
-- statement:
--   The Hom D construction uses the add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L576-L580
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L576-L580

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
variable {R : Type*} [CommRing R] {N n : ℕ} {de : Fin N → ℕ} {F G : MvPolynomial (Fin N × Fin n) R}

theorem Formalism.MainNotions.G.Joints.HomD.add (hF : HomD de F) (hG : HomD de G) : HomD de (F + G) := by sorry
