-- Prove2me | Theorems.hex_df.hex_ca.Thm_Formalism_MainNotions_G_Joints_HomD_sign
-- name    : Formalism.MainNotions.G.Joints.HomD.sign
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:32:51.775119+00:00
-- url     : https://prove2.me/theorems/dfca919d-3213-562b-bccd-abc84c5e0a0f
-- title:
--   Hom D: sign
-- statement:
--   The Hom D construction uses the sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L591-L594
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L591-L594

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

theorem Formalism.MainNotions.G.Joints.HomD.sign (k : ℕ) (hF : HomD de F) : HomD de ((-1) ^ k * F) := by sorry
