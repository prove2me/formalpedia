-- Prove2me | Theorems.hex_f3.hex_ca.Thm_GlobalTheory_ProjVar_Var_val_cx_fnOf
-- name    : GlobalTheory.ProjVar.Var.val_cx_fnOf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:53:46.689769+00:00
-- url     : https://prove2.me/theorems/f3ca0cd7-4c55-5069-8834-496f1d65eb6d
-- title:
--   Var: val cx fn Of
-- statement:
--   The Var construction uses the val cx fn Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/T2SpaceComplexPointsOfProjVariety.lean#L371-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/T2SpaceComplexPointsOfProjVariety.lean#L371-L373

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_52.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceComplexPointsOfProjVariety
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.CxPts
open scoped TensorProduct
open GlobalTheory GlobalTheory.ProjVar
variable {F : Type} [Field F]
open GlobalTheory.ProjVar.Var
variable (Y : Var F) (σ : F →+* ℂ)
variable {Y σ}
variable {y : Y.pts σ} {f f' : Y.FnC σ} {c c' : ℂ}

theorem GlobalTheory.ProjVar.Var.val_cx_fnOf {U : Y.X.Opens} (h : base y ∈ U) (h' : genericPoint Y.X ∈ U)
    (a : Γ(Y.X, U)) : val y (Y.cx σ (fnOf U h' a)) = ev Y.str σ U a y := by sorry
