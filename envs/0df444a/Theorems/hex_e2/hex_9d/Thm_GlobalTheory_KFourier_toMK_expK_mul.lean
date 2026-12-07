-- Prove2me | Theorems.hex_e2.hex_9d.Thm_GlobalTheory_KFourier_toMK_expK_mul
-- name    : GlobalTheory.KFourier.toMK_expK_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:59:38.949746+00:00
-- url     : https://prove2.me/theorems/e29d0528-25f0-5fd5-8e33-d58c2e83b04a
-- title:
--   KFourier: to MK exp K mul
-- statement:
--   The KFourier construction uses the to MK exp K mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsRightKFourierSeriesUnitaryModerateGrowth.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsRightKFourierSeriesUnitaryModerateGrowth.lean#L44-L46

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTypeAllAddOfEquiv
import Definitions.hex_c0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddHsConjLe
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_6f.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefBoundOfCasselmanWallach
import Definitions.hex_7a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimensionalPolyV
import Definitions.hex_15.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CompactUnitaryIntegralConjInvariantStatement
import Definitions.hex_d5.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CompactUnitaryCoordFunMulEqSumStatement
import Definitions.hex_37.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasDerivAtMatrixExpEntryRealStatement
import Definitions.hex_b0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContDiffMatrixRightInvariantDerivativeStatement
import Definitions.hex_72.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ToMKExpKEqMatrixExpRealStatement
import Definitions.hex_b5.hex_03.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CompactUnitaryRightDerivConjInvariantAverageEqStatement
import Definitions.hex_3a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_KFourierCoefficientRapidDecayStatement
import Definitions.hex_d8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSumCompactUnitaryFourierValueOneStatement
import Definitions.hex_5d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRightKFourierSeriesUnitaryModerateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.KFourier
open MeasureTheory Matrix Formalism.REAL GlobalTheory.TypeSum
variable {n : ℕ}

theorem GlobalTheory.KFourier.toMK_expK_mul (ε : Fin n → Bool) (X : Mx n) (hK : inK ε X) (t : ℝ) (x : KG ε) :
    toMK (expK ε X t * x) = NormedSpace.exp (t • X) * toMK x := by sorry
