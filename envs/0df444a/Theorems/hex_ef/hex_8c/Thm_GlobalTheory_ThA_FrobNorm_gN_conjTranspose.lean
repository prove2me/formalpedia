-- Prove2me | Theorems.hex_ef.hex_8c.Thm_GlobalTheory_ThA_FrobNorm_gN_conjTranspose
-- name    : GlobalTheory.ThA.FrobNorm.gN_conjTranspose
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:31:49.606055+00:00
-- url     : https://prove2.me/theorems/ef8ce1f6-83db-58d8-bc69-9265ecb8f540
-- title:
--   Frob Norm: g N conj Transpose
-- statement:
--   The Frob Norm construction uses the g N conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumNormSqEqTrace.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumNormSqEqTrace.lean#L26-L28

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_34.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumNormSqEqTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.FrobNorm
variable {k r : ℕ}

theorem GlobalTheory.ThA.FrobNorm.gN_conjTranspose (g : B.Mat k r) : B.gN gᴴ = B.gN g := by sorry
