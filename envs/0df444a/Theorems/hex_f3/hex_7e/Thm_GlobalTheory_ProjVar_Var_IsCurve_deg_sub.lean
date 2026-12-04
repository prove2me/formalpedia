-- Prove2me | Theorems.hex_f3.hex_7e.Thm_GlobalTheory_ProjVar_Var_IsCurve_deg_sub
-- name    : GlobalTheory.ProjVar.Var.IsCurve.deg_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:04:03.303031+00:00
-- url     : https://prove2.me/theorems/f37ee41d-726e-5df9-adc0-691de5a6e120
-- title:
--   Is Curve: deg sub
-- statement:
--   The Is Curve construction uses the deg sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FinrankRiemannRochNsmulHyperplane.lean#L332-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FinrankRiemannRochNsmulHyperplane.lean#L332-L332

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.Adelic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh
open GlobalTheory GlobalTheory.ProjVar
open GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] (Y : Var F)
variable {Y}
open GlobalTheory.ProjVar.Var.IsCurve
variable {C : Y.Cl} (hC : Y.IsCurve C)
include hC

theorem GlobalTheory.ProjVar.Var.IsCurve.deg_sub (A B : Y.Dv) : Y.deg C (A - B) = Y.deg C A - Y.deg C B := by sorry
