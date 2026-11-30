-- Prove2me | Theorems.hex_f9.hex_c6.Thm_GlobalTheory_SgInf_measurable_lmul_swap
-- name    : GlobalTheory.SgInf.measurable_lmul_swap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:41:23.559779+00:00
-- url     : https://prove2.me/theorems/f9c6e60a-c691-5676-b136-09d94e913d5d
-- title:
--   Sg Inf: measurable lmul swap
-- statement:
--   The Sg Inf construction uses the measurable lmul swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeilFormulaBesselUnitaryIntegrable.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeilFormulaBesselUnitaryIntegrable.lean#L17-L24

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_50.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpen
import Definitions.hex_e5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureRightInvariant
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGroupMatGroupUnimodular
import Definitions.hex_1f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecSmoothAtGapOfDecSmooth
import Definitions.hex_95.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilFormulaBesselUnitaryIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf
variable {k r : ℕ}

theorem GlobalTheory.SgInf.measurable_lmul_swap :
    Measurable (fun p : Mt k r × Mt k r => lmulM (Matrix.of p.2) p.1) := by sorry
