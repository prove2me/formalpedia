-- Prove2me | Theorems.hex_fe.hex_3f.Thm_Formalism_MainNotions_G_Joints_isoH_Y_low
-- name    : Formalism.MainNotions.G.Joints.isoH_Y_low
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:51:22.833238+00:00
-- url     : https://prove2.me/theorems/fe3f6749-bd42-49b1-9997-0e0eb9c653e8
-- title:
--   Joints: iso H Y low
-- statement:
--   The Joints construction uses the iso H Y low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2051-L2073
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2051-L2073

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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.Joints.isoH_Y_low (E : GLOps n K V) (h : GLRel E) (lam : Fin n → ℤ) (v : V) (hv : IsHWV E lam v)
    (c d : Fin n) (hcd : d ≤ c) : ∀ y ∈ isoH_Y E lam v, E c d y ∈ isoH_Y E lam v := by sorry
