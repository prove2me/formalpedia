-- Prove2me | Theorems.hex_df.hex_a6.Thm_GlobalTheory_PTypicalTangent_root_sum
-- name    : GlobalTheory.PTypicalTangent.root_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:48:53.304639+00:00
-- url     : https://prove2.me/theorems/dfa6d357-59a2-49ad-a0c0-2ac04166a29d
-- title:
--   PTypical Tangent: root sum
-- statement:
--   The PTypical Tangent construction uses the root sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsPTypicalTangent.lean#L122-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsPTypicalTangent.lean#L122-L134

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_ca.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtRescaleGood
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_31.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPTypicalTangent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PTypicalTangent
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open Classical
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}

theorem GlobalTheory.PTypicalTangent.root_sum {ζ : C} {l : ℕ} (hζ : IsPrimitiveRoot ζ l) (m : ℕ) :
    ∑ j : Fin l, (ζ ^ (j : ℕ)) ^ m = if l ∣ m then (l : C) else 0 := by sorry
