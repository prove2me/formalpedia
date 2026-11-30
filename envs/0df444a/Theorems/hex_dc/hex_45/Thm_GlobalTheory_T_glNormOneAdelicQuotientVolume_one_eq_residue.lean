-- Prove2me | Theorems.hex_dc.hex_45.Thm_GlobalTheory_T_glNormOneAdelicQuotientVolume_one_eq_residue
-- name    : GlobalTheory.T.glNormOneAdelicQuotientVolume_one_eq_residue
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:34:34.611517+00:00
-- url     : https://prove2.me/theorems/dc456f6a-1ea6-5ec8-9021-10b13eb4aea1
-- title:
--   T: gl Norm One Adelic Quotient Volume one eq residue
-- statement:
--   The T construction uses the gl Norm One Adelic Quotient Volume one eq residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlNormOneAdelicQuotientVolumeOneEqResidueStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlNormOneAdelicQuotientVolumeOneEqResidueStatement.lean#L6-L7

import Mathlib
import Definitions.hex_68.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeOneEqResidue
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_05.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeOneEqResidueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.glNormOneAdelicQuotientVolume_one_eq_residue : ∀ (E : Type) [Field E] [NumberField E], IsTotallyComplex E → glVol E 1 = ENNReal.ofReal (dedekindZeta_residue E * Formalism.HermitianLatticesTheory.vInv E ^ Formalism.HermitianLatticesTheory.fDeg E) := by sorry
