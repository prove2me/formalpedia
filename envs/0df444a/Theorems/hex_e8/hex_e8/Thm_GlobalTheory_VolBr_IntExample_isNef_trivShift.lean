-- Prove2me | Theorems.hex_e8.hex_e8.Thm_GlobalTheory_VolBr_IntExample_isNef_trivShift
-- name    : GlobalTheory.VolBr.IntExample.isNef_trivShift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:18:38.205237+00:00
-- url     : https://prove2.me/theorems/e8e83e2b-8bd6-5c4b-b75f-0df87fa33b5d
-- title:
--   Int Example: is Nef triv Shift
-- statement:
--   The Int Example construction uses the is Nef triv Shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CharZeroFunctionField.lean#L129-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CharZeroFunctionField.lean#L129-L138

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
variable {k : Type} [CommRing k] {X : Scheme.{0}} [IsIntegral X] {p : X ⟶ Sp k}
open GlobalTheory.VolBr.IntExample
open GlobalTheory.Points GlobalTheory.CechPic

theorem GlobalTheory.VolBr.IntExample.isNef_trivShift (t : ℝ) (ht : 0 ≤ t) : (ArithBase.trivShift t).IsNef 0 := by sorry
