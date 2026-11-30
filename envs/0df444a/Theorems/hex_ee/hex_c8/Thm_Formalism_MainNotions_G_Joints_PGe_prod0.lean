-- Prove2me | Theorems.hex_ee.hex_c8.Thm_Formalism_MainNotions_G_Joints_PGe_prod0
-- name    : Formalism.MainNotions.G.Joints.PGe_prod0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:42:25.160576+00:00
-- url     : https://prove2.me/theorems/eec8c977-0c56-57a3-8e63-c5c6f4aea4fc
-- title:
--   Joints: PGe prod0
-- statement:
--   The Joints construction uses the PGe prod0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L931-L933
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L931-L933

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

theorem Formalism.MainNotions.G.Joints.PGe_prod0 {α : Type*} (s : Finset α) (f : α → MvPolynomial σ (LaurentPolynomial B))
    (h : ∀ i ∈ s, PGe 0 (f i)) : PGe 0 (∏ i ∈ s, f i) := by sorry
