-- Prove2me | Theorems.hex_f0.hex_d9.Thm_GlobalTheory_Weight_exists_isSmooth_of_isProjOver
-- name    : GlobalTheory.Weight.exists_isSmooth_of_isProjOver
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:52:23.848771+00:00
-- url     : https://prove2.me/theorems/f0d924b2-fe86-556b-813d-1e692b543f11
-- title:
--   Weight: exists is Smooth of is Proj Over
-- statement:
--   The Weight construction uses the exists is Smooth of is Proj Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightFamilyExistsOfWeightsT2.lean#L87-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightFamilyExistsOfWeightsT2.lean#L87-L91

import Mathlib
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_26.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightFamilyExistsOfWeightsT2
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
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ContDiff Manifold
open GlobalTheory
open CxPts
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ}
open GlobalTheory.Weight

theorem GlobalTheory.Weight.exists_isSmooth_of_isProjOver (h : IsProjOver p) (R : AnRead p σ D) (B : LB Y)
    (hB : B.IsLB) : ∃ φ : Weight p σ B, φ.IsSmooth R := by sorry
