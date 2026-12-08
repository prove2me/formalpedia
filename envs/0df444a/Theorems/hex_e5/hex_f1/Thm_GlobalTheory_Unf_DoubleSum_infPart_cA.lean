-- Prove2me | Theorems.hex_e5.hex_f1.Thm_GlobalTheory_Unf_DoubleSum_infPart_cA
-- name    : GlobalTheory.Unf.DoubleSum.infPart_cA
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T04:04:20.206739+00:00
-- url     : https://prove2.me/theorems/e5f1de1a-17e0-55a7-996d-970b525f9ab9
-- title:
--   Double Sum: inf Part c A
-- statement:
--   The Double Sum construction uses the inf Part c A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaDoubleAbsoluteSumSobolevBound.lean#L77-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaDoubleAbsoluteSumSobolevBound.lean#L77-L83

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_d8.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinateDecayRealEntriesStatement
import Definitions.hex_48.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TsumAdelicMatrixSchwartzMajorantRationalNeTopStatement
import Definitions.hex_0b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorThetaFunctionalMixedSourceModeStatement
import Definitions.hex_85.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergThetaMixedModelTargetOfMixedModelStatement
import Definitions.hex_c9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinatesOfThetaFunctionAreThetaFunctionsStatement
import Definitions.hex_64.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BoundedFunctionalThetaEstimateStatement
import Definitions.hex_2e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharacterAnnihilatorCompactBoxStatement
import Definitions.hex_f2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleSumWeightedBoundStatement
import Definitions.hex_6b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaDoubleAbsoluteSumSobolevBound
import Theorems.hex_5a.hex_94.Thm_GlobalTheory_AdjointPair_infPart_cA
import Theorems.hex_7e.hex_f9.Thm_GlobalTheory_PhaseReal_infPart_cA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open scoped ComplexOrder ENNReal NNReal ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.DoubleSum
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {S S₀ T : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (v : VolM D T.rank ρ)

theorem GlobalTheory.Unf.DoubleSum.infPart_cA {a : AE D} (h : infPart D a = 0) : infPart D (cA D a) = 0 := by sorry
