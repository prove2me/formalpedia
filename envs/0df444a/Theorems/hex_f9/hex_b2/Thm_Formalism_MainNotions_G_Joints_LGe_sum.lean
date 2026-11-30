-- Prove2me | Theorems.hex_f9.hex_b2.Thm_Formalism_MainNotions_G_Joints_LGe_sum
-- name    : Formalism.MainNotions.G.Joints.LGe_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:36:51.647178+00:00
-- url     : https://prove2.me/theorems/f9b2890c-b6ce-4ce4-9e5a-15d7fe65e8d8
-- title:
--   Joints: LGe sum
-- statement:
--   The Joints construction uses the LGe sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L880-L882
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L880-L882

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

theorem Formalism.MainNotions.G.Joints.LGe_sum {α : Type*} (s : Finset α) (f : α → LaurentPolynomial B) (k : ℤ) (h : ∀ i ∈ s, LGe k (f i)) :
    LGe k (∑ i ∈ s, f i) := by sorry
