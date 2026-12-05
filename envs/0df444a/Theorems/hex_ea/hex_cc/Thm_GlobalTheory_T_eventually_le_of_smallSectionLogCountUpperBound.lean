-- Prove2me | Theorems.hex_ea.hex_cc.Thm_GlobalTheory_T_eventually_le_of_smallSectionLogCountUpperBound
-- name    : GlobalTheory.T.eventually_le_of_smallSectionLogCountUpperBound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:17:47.830601+00:00
-- url     : https://prove2.me/theorems/eaccf9f6-0203-5ee2-b5b7-ef3e7754bb81
-- title:
--   T: eventually le of small Section Log Count Upper Bound
-- statement:
--   The T construction uses the eventually le of small Section Log Count Upper Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyLeOfSmallSectionLogCountUpperBoundStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyLeOfSmallSectionLogCountUpperBoundStatement.lean#L10-L11

import Mathlib
import Definitions.hex_a3.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyLeOfSmallSectionLogCountUpperBound
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_08.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyLeOfSmallSectionLogCountUpperBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eventually_le_of_smallSectionLogCountUpperBound : ∀ (D : ℕ) (u β g : ℕ → ℝ) (a γ : ℝ), (∀ m, 0 ≤ β m) → (∀ m, 0 ≤ g m) → Tendsto (fun m : ℕ => β m / (m : ℝ) ^ (D + 1)) atTop (𝓝 a) → Tendsto (fun m : ℕ => g m / (m : ℝ) ^ D) atTop (𝓝 γ) → (∀ m q, 3 ≤ q → u m ≤ bound D q (β m) (g m)) → ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, u m ≤ (a / (D + 1).factorial + ε) * (m : ℝ) ^ (D + 1) := by sorry
