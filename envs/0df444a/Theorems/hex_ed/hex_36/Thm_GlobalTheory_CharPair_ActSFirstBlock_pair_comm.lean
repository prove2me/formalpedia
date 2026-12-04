-- Prove2me | Theorems.hex_ed.hex_36.Thm_GlobalTheory_CharPair_ActSFirstBlock_pair_comm
-- name    : GlobalTheory.CharPair.ActSFirstBlock.pair_comm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:04:58.315656+00:00
-- url     : https://prove2.me/theorems/ed3668ab-2efe-5790-b0ab-0c3d1d224c0d
-- title:
--   Act SFirst Block: pair comm
-- statement:
--   The Act SFirst Block construction uses the pair comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointUpperBlock.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointUpperBlock.lean#L12-L23

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_72.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointUpperBlock
import Theorems.hex_21.hex_c8.Thm_Formalism_EigenvalueLevelCeiling_pair_comm
import Theorems.hex_d6.hex_f0.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_pair_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.ActSFirstBlock
open GlobalTheory.DefLift.BilFischer

theorem GlobalTheory.CharPair.ActSFirstBlock.pair_comm {σ : Type} [Fintype σ] (A B : MvPolynomial σ ℂ) : pair A B = pair B A := by sorry
