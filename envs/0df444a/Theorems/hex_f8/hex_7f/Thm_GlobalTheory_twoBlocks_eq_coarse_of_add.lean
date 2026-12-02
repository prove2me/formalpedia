-- Prove2me | Theorems.hex_f8.hex_7f.Thm_GlobalTheory_twoBlocks_eq_coarse_of_add
-- name    : GlobalTheory.twoBlocks_eq_coarse_of_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:18:46.584587+00:00
-- url     : https://prove2.me/theorems/f87f7afb-e7eb-4c86-9a29-dfb402f775c0
-- title:
--   Global Theory: two Blocks eq coarse of add
-- statement:
--   The Global Theory construction uses the two Blocks eq coarse of add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SecondBlockDetEqBlockDetOfSumPartitions.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SecondBlockDetEqBlockDetOfSumPartitions.lean#L18-L26

import Mathlib
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_b9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondBlockDetEqBlockDetOfSumPartitions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.twoBlocks_eq_coarse_of_add {n r t : ℕ} (hn : n = r + t) :
    (Formalism.L2.DIV.blk2 r : Fin n → ℕ) = fun a => Formalism.L2.Col.coarse r [t] a.val := by sorry
