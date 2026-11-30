-- Prove2me | Theorems.hex_dc.hex_70.Thm_GlobalTheory_HolDS_posDef_one_sub_of_sum_sq_lt
-- name    : GlobalTheory.HolDS.posDef_one_sub_of_sum_sq_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:02:01.697106+00:00
-- url     : https://prove2.me/theorems/dc70d373-5a9e-5d38-b10b-181b3931b6a3
-- title:
--   Hol DS: pos Def one sub of sum sq lt
-- statement:
--   The Hol DS construction uses the pos Def one sub of sum sq lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PosDefOneSubOfSumSqLt.lean#L9-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PosDefOneSubOfSumSqLt.lean#L9-L32

import Mathlib
import Definitions.hex_e4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InstSecondCountable
import Definitions.hex_04.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PosDefOneSubOfSumSqLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.HolDS Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
open scoped ComplexOrder MatrixOrder
open GlobalTheory GlobalTheory.HolDS

theorem GlobalTheory.HolDS.posDef_one_sub_of_sum_sq_lt {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n ℂ)
    (h : ∑ i, ∑ j, ‖M i j‖ ^ 2 < 1) : (1 - Mᴴ * M).PosDef := by sorry
