-- Prove2me | Theorems.hex_e4.hex_d9.Thm_GlobalTheory_TrivFlag_numL_rename
-- name    : GlobalTheory.TrivFlag.numL_rename
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T06:43:35.309042+00:00
-- url     : https://prove2.me/theorems/e4d9d699-5ed4-53fc-95b2-2210fb8f1d3d
-- title:
--   Triv Flag: num L rename
-- statement:
--   The Triv Flag construction uses the num L rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMonomialEqProd.lean#L184-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMonomialEqProd.lean#L184-L204

import Mathlib
import Definitions.hex_bd.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionFormExistsStatement
import Definitions.hex_e0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithClassFormPropertiesStatement
import Definitions.hex_dc.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsTensorProductStatement
import Definitions.hex_c7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsDualBundleStatement
import Definitions.hex_af.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightBoundedByPrimeWeightsStatement
import Definitions.hex_96.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeDivisorsEffectiveFiniteDisjointStatement
import Definitions.hex_58.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralSubschemePrimeFibreStatement
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightOfRationalSectionViaDivisorStatement
import Definitions.hex_da.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGreenDifferenceDeterminantLe
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsAtOfNorms
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_bb.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumEulerCharTwistsFlagTrivialStatement
import Definitions.hex_48.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTrivialNsmulCharPStatement
import Definitions.hex_48.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiDifferenceVanishesOfInvarianceStatement
import Definitions.hex_4d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubschemeProjOverModLStatement
import Definitions.hex_37.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverInducedMetricsArithStatement
import Definitions.hex_dd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonomialEqProd
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_b2.hex_5e.Thm_GlobalTheory_HTMap_Val_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f7.hex_48.Thm_GlobalTheory_NormFam_CoeffsHom_prod
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open scoped Classical
open MvPolynomial
open GlobalTheory GlobalTheory.TrivFlag

theorem GlobalTheory.TrivFlag.numL_rename {ι B : Type} (w : ι → B) (num : Multiset B → ℝ) (d : ℕ) (Ψ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (c : ℝ)
    (h₀ : ∀ (P : MvPolynomial ι ℝ) (e : ℕ), e ≠ d → P.IsHomogeneous e → Ψ P = 0)
    (h : ∀ μ : Multiset ι, Multiset.card μ = d → num (μ.map w) = Ψ (μ.map X).prod / c) (P : MvPolynomial ι ℝ) :
    numL num d (rename w P) = Ψ P / c := by sorry
