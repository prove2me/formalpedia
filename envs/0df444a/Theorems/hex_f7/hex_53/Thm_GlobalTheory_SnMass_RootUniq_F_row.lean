-- Prove2me | Theorems.hex_f7.hex_53.Thm_GlobalTheory_SnMass_RootUniq_F_row
-- name    : GlobalTheory.SnMass.RootUniq.F_row
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:21:00.68026+00:00
-- url     : https://prove2.me/theorems/f7539c9b-1733-5e04-8ec7-4cc40581cc99
-- title:
--   Root Uniq: F row
-- statement:
--   The Root Uniq construction uses the F row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L243-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L243-L251

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp.RootMove
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.RootUniq
variable {k r : ℕ}

theorem GlobalTheory.SnMass.RootUniq.F_row {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) {ι : Type} (U : Matrix (Fin (r + 1)) ι ℂ)
    (i : Fin (2 * r + k + 1)) (hi : i.val < r) (j : ι) : (Fm k r z * U) i j = U ⟨i.val, by omega⟩ j := by sorry
