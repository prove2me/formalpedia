-- Prove2me | Theorems.hex_fe.hex_39.Thm_GlobalTheory_CurvJet_contDiffAt_partial
-- name    : GlobalTheory.CurvJet.contDiffAt_partial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:24:51.489398+00:00
-- url     : https://prove2.me/theorems/fe3912f9-34c8-5143-ae44-1ee12c0943db
-- title:
--   Curv Jet: cont Diff At partial
-- statement:
--   The Curv Jet construction uses the cont Diff At partial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedMixCurvatureLimit.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedMixCurvatureLimit.lean#L25-L31

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMixCurvatureLimit
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.CovTest GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (part IsDens chernMat emb)
open GlobalTheory.FlagFibre (Low uni)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open ReciprocityTheory.AnForm.M (LocPot FinHolAtlas IsPotential IsSection)
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions (IsProjective IsIrreducibleAnalytic IsIrreducibleComponent regularLocus regIntegral normSec absLogNorm boundary rFun poincarePot IsBoundarySetting)
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.Mean4O
open scoped ContDiff ComplexOrder ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.CurvJet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {j k : WithTop ℕ∞} {m : ℕ}
omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

theorem GlobalTheory.CurvJet.contDiffAt_partial {f : ℝ × E → ℂ} {p : ℝ × E} (h : ContDiffAt ℝ k f p)
    (hjk : j + 1 ≤ k) :
    ContDiffAt ℝ j (fun q : ℝ × E => fderiv ℝ (fun x => f (q.1, x)) q.2) p := by sorry
