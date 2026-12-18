-- Prove2me | Theorems.hex_e2.hex_e4.Thm_GlobalTheory_T_second_chern_density_curvature_bound
-- name    : GlobalTheory.T.second_chern_density_curvature_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:34:09.461885+00:00
-- url     : https://prove2.me/theorems/e2e4106f-0d99-5c73-9445-fcdfd7f59a8a
-- title:
--   T: second chern density curvature bound
-- statement:
--   The T construction uses the second chern density curvature bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondChernDensityCurvatureBoundStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondChernDensityCurvatureBoundStatement.lean#L15-L16

import Mathlib
import Definitions.hex_a7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensityCurvatureBound
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_a9.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensityCurvatureBoundStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.second_chern_density_curvature_bound : ∀ (e : ℕ) (T : Type) [Fintype T] (μ : T → ℕ) (C : ℝ), ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (U : Set (V (e + 2))) (H : ∀ τ, V (e + 2) → Matrix (Fin (μ τ)) (Fin (μ τ)) ℂ), (∀ τ, IsPosFrame U (H τ)) → ∀ u ∈ U, ∀ G : Matrix (Fin (e + 2)) (Fin (e + 2)) ℂ, G.PosSemidef → (∀ τ (ξ η : V (e + 2)), opNorm (H τ u) (H τ u) (curv (H τ) u ξ η) ≤ C * gnorm G ξ.ofLp * gnorm G η.ofLp) → |secondChernDensity e (fun ξ₁ η₁ ξ₂ η₂ => ∑ τ, chTwo (H τ) u ξ₁ η₁ ξ₂ η₂) (Matrix.of fun a b => -∑ τ, (curv (H τ) u (bas _ a) (bas _ b)).trace)| ≤ C' * G.det.re := by sorry
