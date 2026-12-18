-- Prove2me | Theorems.hex_ec.hex_5b.Thm_GlobalTheory_HeckeBd_expand
-- name    : GlobalTheory.HeckeBd.expand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:28:19.754631+00:00
-- url     : https://prove2.me/theorems/ec5bc4cb-4ca8-5db9-8d5d-58bb5f30efc5
-- title:
--   Hecke Bd: expand
-- statement:
--   The Hecke Bd construction uses the expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/NewformTwistNorms/NewformNormCoeffPrimeLeOfNotDvdLevel.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/NewformTwistNorms/NewformNormCoeffPrimeLeOfNotDvdLevel.lean#L39-L43

import Mathlib
import Definitions.hex_c8.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_Imports
import Definitions.hex_13.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_NewformTwistNorms_NewformNormCoeffPrimeLeOfNotDvdLevel
import Theorems.hex_6d.hex_54.Thm_Formalism_ELL_QuadraticDifferenceHypotheses_expand
import Theorems.hex_8c.hex_78.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_expand
import Theorems.hex_16.hex_5a.Thm_Formalism_FourierDecayAlt_P_FreeActionExpansion_expand
import Theorems.hex_01.hex_1f.Thm_Formalism_FourierDecayAlt_P_MinorPolynomials_expand
import Theorems.hex_54.hex_c9.Thm_Formalism_FourierDecayAlt_P_PBA_expand
import Theorems.hex_7b.hex_a5.Thm_Formalism_HermitianLattices_Ext_L3_HU_Cell_expand
import Theorems.hex_9b.hex_7e.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_MinorDeterminantBasis_expand
import Theorems.hex_a0.hex_3d.Thm_Formalism_L2_Col_FrameAt_expand
import Theorems.hex_a2.hex_e4.Thm_Formalism_L2_G_Triv_expand
import Theorems.hex_f6.hex_79.Thm_Formalism_MainNotions_TestSideCounting_expand
import Theorems.hex_83.hex_1d.Thm_GlobalTheory_ConjNorm_Line_expand
import Theorems.hex_e1.hex_f3.Thm_GlobalTheory_ThetaLine_expand
import Theorems.hex_27.hex_09.Thm_PI_ComplexConjugateDerivative_expand
import Theorems.hex_17.hex_05.Thm_PI_SlopeSteps_expand
import Theorems.hex_33.hex_27.Thm_PI_UnitaryGroupMassFormula_UsCompose_expand
import Theorems.hex_10.hex_37.Thm_PI_Witt_expand
import Theorems.hex_49.hex_75.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_expand
import Theorems.hex_e6.hex_20.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_expand
import Theorems.hex_16.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthonormalPerpBasis_expand
import Theorems.hex_e9.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_FD_PositiveSpanMatrices_expand
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm
noncomputable section
open GlobalTheory GlobalTheory.HeckeBd

theorem GlobalTheory.HeckeBd.expand (k : ℕ) (g : Newform k) (τ : ℍ) :
    HasSum (fun m : ℕ => g.a m * Function.Periodic.qParam 1 τ ^ m) (g.f τ) := by sorry
