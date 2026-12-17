-- Prove2me | Theorems.hex_f0.hex_7f.Thm_GlobalTheory_ChernReg_JetSmooth_contDiffOn_del_apply
-- name    : GlobalTheory.ChernReg.JetSmooth.contDiffOn_del_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:55:43.304773+00:00
-- url     : https://prove2.me/theorems/f07f561c-5f5f-57f1-94ed-05421c02fb20
-- title:
--   Jet Smooth: cont Diff On del apply
-- statement:
--   The Jet Smooth construction uses the cont Diff On del apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetContDiffOnAndHomogeneous.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetContDiffOnAndHomogeneous.lean#L13-L22

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_77.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetContDiffOnAndHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.ChernReg GlobalTheory.ChernReg.JetSmooth
variable {E X F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

theorem GlobalTheory.ChernReg.JetSmooth.contDiffOn_del_apply {f : X → F} {S : Set X} (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    {W : Set E} {p g : E → X} (hp : ContDiffOn ℝ ∞ p W) (hg : ContDiffOn ℝ ∞ g W)
    (hpW : Set.MapsTo p W S) :
    ContDiffOn ℝ ∞ (fun q => del f (p q) (g q)) W := by sorry
