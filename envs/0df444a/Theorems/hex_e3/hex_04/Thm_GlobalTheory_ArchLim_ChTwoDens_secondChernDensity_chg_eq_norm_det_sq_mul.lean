-- Prove2me | Theorems.hex_e3.hex_04.Thm_GlobalTheory_ArchLim_ChTwoDens_secondChernDensity_chg_eq_norm_det_sq_mul
-- name    : GlobalTheory.ArchLim.ChTwoDens.secondChernDensity_chg_eq_norm_det_sq_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:23:21.195355+00:00
-- url     : https://prove2.me/theorems/e304baae-b50c-5b5c-b206-f778ccf27197
-- title:
--   Ch Two Dens: second Chern Density chg eq norm det sq mul
-- statement:
--   The Ch Two Dens construction uses the second Chern Density chg eq norm det sq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondChernDensityChartFormula.lean#L58-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondChernDensityChartFormula.lean#L58-L111

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMatrixIsForm
import Definitions.hex_5e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensityChartFormula
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchLim GlobalTheory.ArchLim.ChTwoDens

theorem GlobalTheory.ArchLim.ChTwoDens.secondChernDensity_chg_eq_norm_det_sq_mul {e : ℕ} (Θ : V (e + 2) → V (e + 2) → V (e + 2) → V (e + 2) → ℂ)
    (J A : Matrix (Fin (e + 2)) (Fin (e + 2)) ℂ) (T : V (e + 2) → V (e + 2))
    (hT : ∀ j, T (bas _ j) = ∑ a, J a j • bas _ a)
    (hl : ∀ (x y : Fin (e + 2) → ℂ) (η η' : V (e + 2)), Θ (∑ a, x a • bas _ a) η (∑ c, y c • bas _ c) η' =
      ∑ a, ∑ c, x a * y c * Θ (bas _ a) η (bas _ c) η')
    (hr : ∀ (x y : Fin (e + 2) → ℂ) (ξ ξ' : V (e + 2)), Θ ξ (∑ a, x a • bas _ a) ξ' (∑ c, y c • bas _ c) =
      ∑ a, ∑ c, star (x a) * star (y c) * Θ ξ (bas _ a) ξ' (bas _ c)) :
    secondChernDensity e (fun a b c d => Θ (T a) (T b) (T c) (T d)) (chg J A) = ‖J.det‖ ^ 2 * secondChernDensity e Θ A := by sorry
