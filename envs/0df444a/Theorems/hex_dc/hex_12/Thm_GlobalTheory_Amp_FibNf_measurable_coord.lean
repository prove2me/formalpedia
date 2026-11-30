-- Prove2me | Theorems.hex_dc.hex_12.Thm_GlobalTheory_Amp_FibNf_measurable_coord
-- name    : GlobalTheory.Amp.FibNf.measurable_coord
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:05:48.662328+00:00
-- url     : https://prove2.me/theorems/dc122e63-7bd4-5ca9-87fb-32450f0b3609
-- title:
--   Fib Nf: measurable coord
-- statement:
--   The Fib Nf construction uses the measurable coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FibreGramNumberNullAndCutoffIntegralBound.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FibreGramNumberNullAndCutoffIntegralBound.lean#L60-L63

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorph
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
import Definitions.hex_ee.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnipotentMulVecMiddleVec
import Definitions.hex_0c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberAndFibreSetsMeasurableStatement
import Definitions.hex_0c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberNormalFormEqGramProjectionStatement
import Definitions.hex_4c.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OffBlockEntriesBoundedNormalFormPairOfFlagsStatement
import Definitions.hex_1d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RadicalCoordinatesBoundedMajorantLengthsStatement
import Definitions.hex_aa.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeGramConditionCodimTwoThreeStatement
import Definitions.hex_4c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThreeBoxesVolumeProductLeExplicitPowerStatement
import Definitions.hex_6f.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerNormalFormBlockUnitriangularStatement
import Definitions.hex_96.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FibreGramNumberNullAndCutoffIntegralBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.FibNf

theorem GlobalTheory.Amp.FibNf.measurable_coord (k r : ℕ) : Measurable fun q : (UT r → ℂ) × PPar k r =>
    (Matrix.of.symm (uEmb k r (upper q.1) * pOf k r q.2) : Mt k r) := by sorry
