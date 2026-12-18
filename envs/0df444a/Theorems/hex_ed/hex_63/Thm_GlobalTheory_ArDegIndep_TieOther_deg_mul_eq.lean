-- Prove2me | Theorems.hex_ed.hex_63.Thm_GlobalTheory_ArDegIndep_TieOther_deg_mul_eq
-- name    : GlobalTheory.ArDegIndep.TieOther.deg_mul_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T06:46:04.701806+00:00
-- url     : https://prove2.me/theorems/ed63d617-fd6a-522e-a781-091c0cbb39ee
-- title:
--   Tie Other: deg mul eq
-- statement:
--   The Tie Other construction uses the deg mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeLinearRootSum.lean#L74-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeLinearRootSum.lean#L74-L115

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChgEqChgWith
import Definitions.hex_a8.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DualRef
import Definitions.hex_53.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__GenericOfIsIsoRestrict_b1b2d6bc2924fe46
import Definitions.hex_cd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCalcNumOn
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_c8.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothPotentialTruncation
import Definitions.hex_8d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsTensorProduct
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsDualBundle
import Definitions.hex_72.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsTensorPower
import Definitions.hex_c2.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateWeightSmoothNormalization
import Definitions.hex_a0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsPullbackAlongCover
import Definitions.hex_17.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementGenericDegree
import Definitions.hex_58.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricOfSameNormsStatement
import Definitions.hex_27.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRefinementOfCoverAndModel
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialNumeratorLinearExtension
import Definitions.hex_3c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenPotentialSmoothPullback
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLeOfIsAlgebraic
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_65.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArTopTrue
import Definitions.hex_88.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullback
import Definitions.hex_65.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeLinearRootSum
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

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
open GlobalTheory GlobalTheory.ArDegIndep GlobalTheory.ArDegIndep.TieOther
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ArInt
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.ArDegIndep.TieOther.deg_mul_eq (hC : GlobalTheory.Published.ArCalc) {C : CxSt F} (V : Cover Y) (M : TrueGeo.Model Y) {e : ℕ} (he : Y.dim = e)
    {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → Adl C Y) (L : ι → HermLB M.p) (m : ℕ+)
    (hI : ∀ i, (A i).Induced M (L i) m 0) {Ψ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ}
    (hΨ : haveI := M.ar.isIntegral; IsArFun L Y.dim Ψ) (G : κ → HermLB V.p) (f : κ → Y.X → Y.Fn)
    (a : κ → ∀ σ : F →+* ℂ, Pts Y σ → ℝ) (l : κ → ∀ v : HeightOneSpectrum (𝓞 F), Ext v → AlgPt Y → ℝ)
    (hG : ∀ k, Norms V (G k) (f k) (a k) (l k)) {Φ : MvPolynomial κ ℝ →ₗ[ℝ] ℝ} (hΦ : IsArFun G e Φ)
    (n : ι → ℤ) (n' : κ → ℤ) (hf : ∀ x, ∏ i, (genAt (A i).D x ^ (m : ℕ)) ^ n i = ∏ k, f k x ^ n' k)
    (ha : ∀ σ y, ∑ i, (n i : ℝ) * ((m : ℕ) * lnAdl (A i) σ y) = ∑ k, (n' k : ℝ) * a k σ y)
    (hl : ∀ v w y, ∑ i, (n i : ℝ) * ((m : ℕ) * (A i).lg v w y) = ∑ k, (n' k : ℝ) * l k v w y) :
    (V.deg : ℝ) * Ψ (lin (fun i => (n i : ℝ)) ^ (e + 1)) = Φ (lin (fun k => (n' k : ℝ)) ^ (e + 1)) := by sorry
