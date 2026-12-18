-- Prove2me | Theorems.hex_ea.hex_f0.Thm_GlobalTheory_RadicalRootComparison_smul_eq_smul_of_norms
-- name    : GlobalTheory.RadicalRootComparison.smul_eq_smul_of_norms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T06:40:13.730336+00:00
-- url     : https://prove2.me/theorems/eaf0a30c-350b-579e-9102-eb1b96f3fce4
-- title:
--   Radical Root Comparison: smul eq smul of norms
-- statement:
--   The Radical Root Comparison construction uses the smul eq smul of norms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeComparisonRootMetrics.lean#L97-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeComparisonRootMetrics.lean#L97-L127

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_69.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticSelfIntersectionFormula
import Definitions.hex_e4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChgEqChgWith
import Definitions.hex_3c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenPotentialSmoothPullback
import Definitions.hex_c8.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothPotentialTruncation
import Definitions.hex_0c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionFormExists
import Definitions.hex_f0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithClassFormProperties
import Definitions.hex_a2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelMapSurjectiveBirational
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLeOfIsAlgebraic
import Definitions.hex_88.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullback
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_a8.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DualRef
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_9c.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeComparisonRootMetrics
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RadicalRootComparison
open GlobalTheory.VertForm GlobalTheory.CoverNorm GlobalTheory.ProjVar
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.RadicalRootComparison.smul_eq_smul_of_norms (hA : GlobalTheory.Published.ArCalc) {C : CxSt F} (V : Cover Y) (M : GlobalTheory.TrueGeo.Model Y) {ι : Type}
    [Fintype ι] (A : ι → Adl C Y) (L : ι → GlobalTheory.HermLB M.p) (m : ℕ+) (hL : ∀ i, (A i).Induced M (L i) m 0)
    {Ψ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ} (hΨ : haveI := M.ar.isIntegral; IsArFun L Y.dim Ψ) (N : ι → GlobalTheory.HermLB V.p)
    (hN : ∀ i, Norms V (N i) (fun x => genAt (A i).D x) (fun σ y => lnAdl (A i) σ y) fun v e y => (A i).lg v e y)
    {d : ℕ} (hdim : Y.dim = d) {Φ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ} (hΦ : IsArFun N d Φ) :
    ((m : ℕ) : ℝ) ^ (d + 1) • Φ = (V.deg : ℝ) • Ψ := by sorry
