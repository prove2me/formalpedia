-- Prove2me | Theorems.hex_eb.hex_dc.Thm_Formalism_MainNotions_G_Joints_split_hwv
-- name    : Formalism.MainNotions.G.Joints.split_hwv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:51:31.973117+00:00
-- url     : https://prove2.me/theorems/ebdcf1a6-ce3a-40eb-bf3f-102318a66c1d
-- title:
--   Joints: split hwv
-- statement:
--   The Joints construction uses the split hwv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2431-L2458
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2431-L2458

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
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)

theorem Formalism.MainNotions.G.Joints.split_hwv (A C : Submodule K V) (hA : Stab E A) (hC : Stab E C) (hAC : A ⊓ C = ⊥) (nu : Fin n → ℤ)
    (a c : V) (ha : a ∈ A) (hc : c ∈ C) (hv : IsHWV E nu (a + c)) :
    a ∈ weightSp E nu ∧ ∀ i j, i < j → E i j a = 0 := by sorry
