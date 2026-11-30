-- Prove2me | Theorems.hex_e5.hex_e5.Thm_Formalism_MainNotions_G_Joints_fock_add_right
-- name    : Formalism.MainNotions.G.Joints.fock_add_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:06:58.359634+00:00
-- url     : https://prove2.me/theorems/e5e519f2-4a46-45a3-b360-4a108789c039
-- title:
--   Joints: fock add right
-- statement:
--   The Joints construction uses the fock add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1474-L1478
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1474-L1478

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

theorem Formalism.MainNotions.G.Joints.fock_add_right (F G G' : MvPolynomial σ K) : fock F (G + G') = fock F G + fock F G' := by sorry
