-- Prove2me | Theorems.hex_ec.hex_a2.Thm_GlobalTheory_SuperposS_symplOH_zero_right
-- name    : GlobalTheory.SuperposS.symplOH_zero_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T00:06:51.861354+00:00
-- url     : https://prove2.me/theorems/eca26520-7550-57ed-8065-109e0ca994d5
-- title:
--   Superpos S: sympl OH zero right
-- statement:
--   The Superpos S construction uses the sympl OH zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsThetaFunctionSuperpositionOrthogonalSlices.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsThetaFunctionSuperpositionOrthogonalSlices.lean#L26-L27

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_f6.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ContinuousResTSymm
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Definitions.hex_80.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousIsotropicSandwichMeanTranslation
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsInfFamFamily
import Definitions.hex_86.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContDiffHeisenbergSuperpositionThetaFunctionRealStatement
import Definitions.hex_15.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunctionSuperpositionOrthogonalSlices
import Theorems.hex_93.hex_b0.Thm_GlobalTheory_FinTranslate_symplOH_zero_right
import Theorems.hex_c1.hex_9f.Thm_GlobalTheory_MixModel_symplOH_zero_right
import Theorems.hex_67.hex_9a.Thm_GlobalTheory_WeilVacMove_symplOH_zero_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.SuperposS
variable {D : D7}

theorem GlobalTheory.SuperposS.symplOH_zero_right {S T : HSp D} (x : WO S T) : symplOH S T x 0 = 0 := by sorry
