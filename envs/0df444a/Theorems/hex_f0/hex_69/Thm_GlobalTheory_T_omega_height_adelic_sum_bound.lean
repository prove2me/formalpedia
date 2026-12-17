-- Prove2me | Theorems.hex_f0.hex_69.Thm_GlobalTheory_T_omega_height_adelic_sum_bound
-- name    : GlobalTheory.T.omega_height_adelic_sum_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:07:13.017083+00:00
-- url     : https://prove2.me/theorems/f069ecd2-476c-54e9-87bd-3c7c24150f4c
-- title:
--   T: omega height adelic sum bound
-- statement:
--   The T construction uses the omega height adelic sum bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaHeightAdelicSumBound.lean#L275-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaHeightAdelicSumBound.lean#L275-L312

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepLatZero
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_14.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCombinationCoeffUnique
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_37.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricFrameEqRiemannFormAtInteriorPoint
import Definitions.hex_58.hex_47.Def_Development_AutomorphicArithmetic_DivisorFrames_HeightLogNormFormula
import Definitions.hex_95.hex_3f.Def_Development_AutomorphicArithmetic_DivisorFrames_FibreHermitianEmbedding
import Definitions.hex_6a.hex_d1.Def_Development_AutomorphicArithmetic_DivisorFrames_DualNumberTangentCoordinates
import Definitions.hex_be.hex_de.Def_Development_AutomorphicArithmetic_DivisorFrames_LieLatticeGenerator
import Definitions.hex_94.hex_86.Def_Development_AutomorphicArithmetic_DivisorFrames_LatticeGradingLogProduct
import Definitions.hex_83.hex_c6.Def_Development_AutomorphicArithmetic_DivisorFrames_PadicLogSumEqArchimedean
import Definitions.hex_07.hex_86.Def_Development_AutomorphicArithmetic_DivisorFrames_CoordinateEigenframeHeight
import Definitions.hex_4e.hex_f2.Def_Development_AutomorphicArithmetic_DivisorFrames_PosDefLetterBlockMatrix
import Definitions.hex_15.hex_70.Def_Development_AutomorphicArithmetic_DivisorFrames_HermitianDistinctLettersOrthogonal
import Definitions.hex_b3.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaHeightAdelicSumBound
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a8.hex_01.Thm_Formalism_PairingDivisionLocalBalance_GeV_int
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_9f.hex_53.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Cartier
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LieHt GlobalTheory.LieRead GlobalTheory.GradedNorm GlobalTheory.Mean4O
open scoped ComplexOrder
set_option autoImplicit false
open GlobalTheory.OmRead GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.HeightParts

theorem GlobalTheory.T.omega_height_adelic_sum_bound : Hypotheses2 → HypothesesH → OnObj fun D O _ _ H _ => ∃ C : ℝ, ∀ y : Pt O.s, y ∈ H.int → ∀ (K : Type) [Field K] [NumberField K] (F : SemiFib K) (ι : K →+* Qb) (h : HermFam K (Fin F.P₀.g → K)), FibTie O y F ι → F.IsHerm h → |omHt O O.met.hm y - adelSum h F.lieLat / Module.finrank ℚ K| ≤ C := by sorry
