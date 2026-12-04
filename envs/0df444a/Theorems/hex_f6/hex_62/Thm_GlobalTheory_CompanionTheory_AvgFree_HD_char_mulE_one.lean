-- Prove2me | Theorems.hex_f6.hex_62.Thm_GlobalTheory_CompanionTheory_AvgFree_HD_char_mulE_one
-- name    : GlobalTheory.CompanionTheory.AvgFree.HD.char_mulE_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:05:09.459976+00:00
-- url     : https://prove2.me/theorems/f662bad7-0094-51e1-bdf3-c36bf811bd2d
-- title:
--   HD: char mul E one
-- statement:
--   The HD construction uses the char mul E one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalScalingMeasureByUnit.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalScalingMeasureByUnit.lean#L63-L67

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_22.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_PseudoMetrizableAEf
import Definitions.hex_3d.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalScalingMeasureByUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.AvgFree MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AvgFree GlobalTheory.CompanionTheory.AvgFree.HD
open PI.IwaMeasEx.MH GlobalTheory.CompanionTheory.SW
variable {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
variable [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]

theorem GlobalTheory.CompanionTheory.AvgFree.HD.char_mulE_one : addEquivAddHaarChar (mulE (1 : Bˣ)) = 1 := by sorry
