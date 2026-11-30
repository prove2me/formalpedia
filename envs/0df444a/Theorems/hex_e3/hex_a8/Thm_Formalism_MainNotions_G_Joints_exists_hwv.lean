-- Prove2me | Theorems.hex_e3.hex_a8.Thm_Formalism_MainNotions_G_Joints_exists_hwv
-- name    : Formalism.MainNotions.G.Joints.exists_hwv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:32:59.1817+00:00
-- url     : https://prove2.me/theorems/e3a85778-b6b4-5325-81d0-70f6d54a7d59
-- title:
--   Joints: exists hwv
-- statement:
--   The Joints construction uses the exists hwv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1855-L1891
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1855-L1891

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

theorem Formalism.MainNotions.G.Joints.exists_hwv (E : GLOps n K V) [CharZero K] (h : GLRel E) (hwt : (⨆ mu : Fin n → ℤ, weightSp E mu) = ⊤)
    (W : Submodule K V) [FiniteDimensional K W] (hW : Stab E W) (hne : W ≠ ⊥) :
    ∃ mu, ∃ v ∈ W, IsHWV E mu v := by sorry
