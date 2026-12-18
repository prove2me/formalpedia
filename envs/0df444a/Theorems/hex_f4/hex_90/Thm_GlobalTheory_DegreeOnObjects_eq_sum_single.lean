-- Prove2me | Theorems.hex_f4.hex_90.Thm_GlobalTheory_DegreeOnObjects_eq_sum_single
-- name    : GlobalTheory.DegreeOnObjects.eq_sum_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T06:50:39.737075+00:00
-- url     : https://prove2.me/theorems/f4901a88-1527-5f9e-8ee7-1a41f25bda97
-- title:
--   Degree On Objects: eq sum single
-- statement:
--   The Degree On Objects construction uses the eq sum single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightDegreeOfPublished.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightDegreeOfPublished.lean#L22-L33

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_3d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialNumeratorLinearExtensionStatement
import Definitions.hex_ac.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenPotentialSmoothPullbackStatement
import Definitions.hex_fd.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeComparisonRootMetricsStatement
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_65.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArTopTrue
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_3c.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsKitWithKitWith
import Definitions.hex_5e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightDegreeOfPublished
import Theorems.hex_4b.hex_1b.Thm_Formalism_L2_DIV_eq_sum_single
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_8b.hex_b5.Thm_GlobalTheory_LieFrame_eq_sum_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_40.hex_64.Thm_ReciprocityTheory_PGsh_Up_eq_sum_single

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
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.DegreeOnObjects

theorem GlobalTheory.DegreeOnObjects.eq_sum_single {τ : Type} [Fintype τ] [DecidableEq τ] {n : ℕ} (u : τ → Fin n → ℝ) :
    u = ∑ x : τ × Fin n, u x.1 x.2 • (Pi.single x.1 (Pi.single x.2 (1 : ℝ)) : τ → Fin n → ℝ) := by sorry
