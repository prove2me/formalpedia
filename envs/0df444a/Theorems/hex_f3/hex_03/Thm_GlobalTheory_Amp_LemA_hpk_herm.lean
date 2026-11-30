-- Prove2me | Theorems.hex_f3.hex_03.Thm_GlobalTheory_Amp_LemA_hpk_herm
-- name    : GlobalTheory.Amp.LemA.hpk_herm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:39:29.327583+00:00
-- url     : https://prove2.me/theorems/f303a92f-9b27-43ed-913c-ce70fbabc673
-- title:
--   Lem A: hpk herm
-- statement:
--   The Lem A construction uses the hpk herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoFlagsGramNumberMulTopMinorNormLeTwoPow.lean#L83-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoFlagsGramNumberMulTopMinorNormLeTwoPow.lean#L83-L83

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_cd.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberMulTopMinorNormLeTwoPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.LemA
variable {k r : ℕ}

theorem GlobalTheory.Amp.LemA.hpk_herm : (Hpk k r)ᴴ = Hpk k r := by sorry
