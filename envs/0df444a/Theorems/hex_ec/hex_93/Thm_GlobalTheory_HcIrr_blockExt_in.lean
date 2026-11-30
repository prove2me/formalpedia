-- Prove2me | Theorems.hex_ec.hex_93.Thm_GlobalTheory_HcIrr_blockExt_in
-- name    : GlobalTheory.HcIrr.blockExt_in
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:07:46.166463+00:00
-- url     : https://prove2.me/theorems/ec9342f6-ab9a-45c9-b8d5-e84f4c42e747
-- title:
--   Hc Irr: block Ext in
-- statement:
--   The Hc Irr construction uses the block Ext in property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviTensorBlockExt.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviTensorBlockExt.lean#L50-L53

import Mathlib
import Definitions.hex_ef.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabLeBlockTri
import Definitions.hex_ef.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTensorBlockExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HcIrr
open Formalism.IrreducibleCountingLemmas.TYPES Formalism.L2.DIV
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {r s : ℕ}

theorem GlobalTheory.HcIrr.blockExt_in (b : Fin r → Fin s) (c : Fin s) (g : GL {i // b i = c} K) (i j : {i // b i = c}) :
    (((blockExt b c g : blockTri (κ := K) (natBlocks b)) : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) i.1 j.1 =
      (g : Matrix _ _ K) i j := by sorry
