-- Prove2me | Theorems.hex_db.hex_a6.Thm_P2M_GlobalTheory_Weight_pull___11e08d8efad4
-- name    : P2M_GlobalTheory_Weight_pull___11e08d8efad4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:44:27.934554+00:00
-- url     : https://prove2.me/theorems/dba6b029-84fc-500b-9f74-19660217920c
-- title:
--   P2 M Global Theory Weight pull   11e08d8efad4: P2 M Global Theory Weight pull   11e08d8efad4
-- statement:
--   The P2 M Global Theory Weight pull   11e08d8efad4 construction uses the P2 M Global Theory Weight pull   11e08d8efad4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NoCommonZeroCombVal.lean#L477-L480
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NoCommonZeroCombVal.lean#L477-L480

import Mathlib
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NoCommonZeroCombVal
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ContDiff TensorProduct
open GlobalTheory
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ}
open CxPts
open GlobalTheory.Weight
variable {A B : LB Y} (φ : Weight p σ B) {y : CxPts p σ} {s : B.ι → CxPts p σ → ℂ}

theorem P2M_GlobalTheory_Weight_pull___11e08d8efad4 {Y' : Scheme.{0}} {p' : Y' ⟶ Sp k} (f : Y' ⟶ Y) (hf : f ≫ p = p')
    (j : PUnit → B.ι) (z : CxPts p' σ) :
    (φ.pull f hf).φ j z = φ.φ (j PUnit.unit) (PtsOver.map f hf _ z) := by sorry

alias «GlobalTheory».«Weight».«pull_φ» := P2M_GlobalTheory_Weight_pull___11e08d8efad4
