-- Prove2me | Theorems.hex_f4.hex_d3.Thm_GlobalTheory_PlaceBallNormLemmas_compl_dense
-- name    : GlobalTheory.PlaceBallNormLemmas.compl_dense
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:16:11.647275+00:00
-- url     : https://prove2.me/theorems/f4d35b24-c2ae-5d98-aa25-2bca1938e029
-- title:
--   Place Ball Norm Lemmas: compl dense
-- statement:
--   The Place Ball Norm Lemmas construction uses the compl dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseRangeOfIsAlgClosed.lean#L152-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseRangeOfIsAlgClosed.lean#L152-L159

import Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
import Definitions.hex_74.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockPairCycPow
import Definitions.hex_fc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseRangeOfIsAlgClosed
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.PlaceBallNormLemmas
variable {l : ℕ} [Fact l.Prime]
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
omit [NumberField E]

theorem GlobalTheory.PlaceBallNormLemmas.compl_dense (τ : E →+* PadicAlgCl l) : (compl τ : Set (PadicAlgCl l)) ⊆ closure (Set.range τ) := by sorry
