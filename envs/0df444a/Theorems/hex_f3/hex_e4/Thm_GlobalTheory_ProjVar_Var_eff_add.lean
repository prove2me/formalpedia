-- Prove2me | Theorems.hex_f3.hex_e4.Thm_GlobalTheory_ProjVar_Var_eff_add
-- name    : GlobalTheory.ProjVar.Var.eff_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:38:12.309815+00:00
-- url     : https://prove2.me/theorems/f3e44416-9b1f-5931-8da1-d055383ef2bf
-- title:
--   Var: eff add
-- statement:
--   The Var construction uses the eff add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemRiemannRochSpaceIffRegularAtEverywhere.lean#L181-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemRiemannRochSpaceIffRegularAtEverywhere.lean#L181-L182

import Mathlib
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContractsOfConstant
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CechPic GlobalTheory.Adelic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh
open GlobalTheory GlobalTheory.ProjVar
open GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] (Y : Var F)

theorem GlobalTheory.ProjVar.Var.eff_add (a b : Y.Dv) (ha : Y.Eff a) (hb : Y.Eff b) : Y.Eff (a + b) := by sorry
