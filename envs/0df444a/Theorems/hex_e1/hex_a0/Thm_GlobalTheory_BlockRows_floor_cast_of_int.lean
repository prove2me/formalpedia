-- Prove2me | Theorems.hex_e1.hex_a0.Thm_GlobalTheory_BlockRows_floor_cast_of_int
-- name    : GlobalTheory.BlockRows.floor_cast_of_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:31:47.58771+00:00
-- url     : https://prove2.me/theorems/e1a05e75-875e-5f91-a970-8aa40580ec26
-- title:
--   Block Rows: floor cast of int
-- statement:
--   The Block Rows construction uses the floor cast of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FloorCastOfInt.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FloorCastOfInt.lean#L11-L17

import Mathlib
import Definitions.hex_02.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalDegreeLower
import Definitions.hex_6a.hex_9c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_LiftErrorLocal
import Definitions.hex_87.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FloorCastOfInt
import Theorems.hex_e0.hex_9e.Thm_Formalism_MainNotions_DIV_Inh_aMinusQ_mono
import Theorems.hex_bc.hex_3b.Thm_Formalism_MainNotions_DIV_Inh_aPlusQ_anti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory NumberField IsDedekindDomain
open GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts GlobalTheory.BlockSizes
open Formalism.MainNotions.DIV.Inh (aPlusQ_anti aMinusQ_mono)
open GlobalTheory GlobalTheory.BlockRows

theorem GlobalTheory.BlockRows.floor_cast_of_int {x : ℚ} (h : ∃ z : ℤ, x = z) (h1 : 1 ≤ x) : ((⌊x⌋₊ : ℕ) : ℚ) = x := by sorry
