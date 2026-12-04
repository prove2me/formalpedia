-- Prove2me | Theorems.hex_fd.hex_7e.Thm_GlobalTheory_VolBr_isBallFam_int
-- name    : GlobalTheory.VolBr.isBallFam_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:18:16.431862+00:00
-- url     : https://prove2.me/theorems/fd7ea92f-6575-5f30-b8e1-f68ff8d24960
-- title:
--   Vol Br: is Ball Fam int
-- statement:
--   The Vol Br construction uses the is Ball Fam int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CharZeroFunctionField.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CharZeroFunctionField.lean#L24-L33

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.Cartier
open GlobalTheory GlobalTheory.VolBr

theorem GlobalTheory.VolBr.isBallFam_int : IsBallFam (⊤ : AddSubgroup ℤ) fun r => {x | |(x : ℝ)| ≤ r} := by sorry
