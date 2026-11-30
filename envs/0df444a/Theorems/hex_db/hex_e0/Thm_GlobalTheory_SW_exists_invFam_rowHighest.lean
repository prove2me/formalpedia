-- Prove2me | Theorems.hex_db.hex_e0.Thm_GlobalTheory_SW_exists_invFam_rowHighest
-- name    : GlobalTheory.SW.exists_invFam_rowHighest
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:47:12.70715+00:00
-- url     : https://prove2.me/theorems/dbe095b6-4ff3-5904-9962-dd3d1442d1dd
-- title:
--   SW: exists inv Fam row Highest
-- statement:
--   The SW construction uses the exists inv Fam row Highest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsFamilyInvariantOfFockInner.lean#L50-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsFamilyInvariantOfFockInner.lean#L50-L62

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
import Definitions.hex_94.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsFamilyInvariantOfFockInner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW

theorem GlobalTheory.SW.exists_invFam_rowHighest : ∀ (T : Type) [Fintype T] [DecidableEq T] (p q n : ℕ)
    (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ), p + q ≤ n →
    ∃ (m : ℕ) (P : Fin m → Harm.Poly ℂ T p q (Fin n)), (∀ j, P j ∈ Harm.rowHighest ℂ c c') ∧
      (∃ j, P j ≠ 0) ∧ InvFam P := by sorry
