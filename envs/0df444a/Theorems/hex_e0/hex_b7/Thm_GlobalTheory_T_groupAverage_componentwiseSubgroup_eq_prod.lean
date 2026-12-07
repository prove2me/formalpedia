-- Prove2me | Theorems.hex_e0.hex_b7.Thm_GlobalTheory_T_groupAverage_componentwiseSubgroup_eq_prod
-- name    : GlobalTheory.T.groupAverage_componentwiseSubgroup_eq_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:05:35.020906+00:00
-- url     : https://prove2.me/theorems/e0b70ff2-d581-5255-ad08-2a3d889ef47c
-- title:
--   T: group Average componentwise Subgroup eq prod
-- statement:
--   The T construction uses the group Average componentwise Subgroup eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupAverageComponentwiseSubgroupEqProdStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupAverageComponentwiseSubgroupEqProdStatement.lean#L8-L9

import Mathlib
import Definitions.hex_61.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupAverageComponentwiseSubgroupEqProd
import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_23.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupAverageComponentwiseSubgroupEqProdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter GlobalTheory.BCT
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.groupAverage_componentwiseSubgroup_eq_prod : ∀ (ι G : Type) [Group G] (H : ι → Type) [∀ i, Group (H i)] (p : ∀ i, G →* H i) (K : Subgroup G) (KH : ∀ i, Subgroup (H i)) (hK : ∀ x : G, x ∈ K ↔ ∀ i, p i x ∈ KH i) (u : ∀ i, KH i → ℂ), (∀ y : ∀ i, H i, (∀ᶠ i in cofinite, y i ∈ KH i) → ∃ x : G, ∀ i, p i x = y i) → (∀ i, (rStab (u i)).index ≠ 0) → (∀ᶠ i in cofinite, ∀ k, u i k = 1) → avg (fun k : K => ∏ᶠ i, u i ⟨p i k, (hK k).1 k.2 i⟩) = ∏ᶠ i, avg (u i) := by sorry
