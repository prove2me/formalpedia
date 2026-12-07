-- Prove2me | Theorems.hex_ea.hex_48.Thm_GlobalTheory_CompanionTheory_KoszulCount_interNum_eq_ncard
-- name    : GlobalTheory.CompanionTheory.KoszulCount.interNum_eq_ncard
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:47:30.949217+00:00
-- url     : https://prove2.me/theorems/ea4861fa-daf3-5a0b-9a38-a72c147efd15
-- title:
--   Koszul Count: inter Num eq ncard
-- statement:
--   The Koszul Count construction uses the inter Num eq ncard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AeZeroCountEqIntersection.lean#L53-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AeZeroCountEqIntersection.lean#L53-L90

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_8e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericResidueLinearIndependence
import Definitions.hex_1c.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_InterNumEqSumLengthMulInterNumRed
import Definitions.hex_a6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricallyConnectedOfSurjective
import Definitions.hex_30.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodStalks
import Definitions.hex_e3.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AePolynomialNonvanishingStatement
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericSectionsCotangentIndepStatement
import Definitions.hex_50.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeaklyRegularOfCotangentIndepStatement
import Definitions.hex_05.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VarietyStalkRegularDimStatement
import Definitions.hex_e9.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperplaneCutGoodStalksStatement
import Definitions.hex_34.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerCharZeroDimSupportStatement
import Definitions.hex_bc.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedPointsCountComplexStatement
import Definitions.hex_cc.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AeZeroCountEqIntersection
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.Published.ArDegreeModel GlobalTheory.QCoh
open IsLocalRing
open GlobalTheory.CompanionTheory.KoszulCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KoszulCount

theorem GlobalTheory.CompanionTheory.KoszulCount.interNum_eq_ncard {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    [Algebra K Γ(X, ⊤)] (hp : IsProjOver (strHom K X)) {L : LB X} (hL : L.IsLB) (d : ℕ) :
    ∀ (F : X.Modules) [IsFiniteQC F], FiniteCohTwists K F → suppDim F ≤ (d : ℕ) →
      ∀ t : Fin d → L.Sec, GoodStalks F t →
        interNum K F (fun _ : Fin d => L) =
            ((support F ∩ {x | ∀ j, x ∉ nonzeroLocus (t j)}).ncard : ℤ) ∧
          ∀ x ∈ support F ∩ {x | ∀ j, x ∉ nonzeroLocus (t j)}, IsClosed ({x} : Set X) := by sorry
