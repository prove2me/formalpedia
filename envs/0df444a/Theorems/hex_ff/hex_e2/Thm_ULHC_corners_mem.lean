-- Prove2me | Theorems.hex_ff.hex_e2.Thm_ULHC_corners_mem
-- name    : ULHC.corners_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T02:56:42.033477+00:00
-- url     : https://prove2.me/theorems/ffe2c9ac-15e1-4e2b-9533-2aefd27da508
-- title:
--   ULHC: corners mem
-- statement:
--   The ULHC construction uses the corners mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Enum.lean#L180-L183
-- source:
--   https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Enum.lean#L180-L183

import Definitions.hex_0d.hex_75.Def_ULHC_CrPath
import Definitions.hex_96.hex_fd.Def_ULHC_Comp
import Definitions.hex_ef.hex_96.Def_ULHC_Phase2
import Definitions.hex_b7.hex_d1.Def_ULHC_Enum
set_option autoImplicit true
open ULHC
open Finset
variable {V : Finset Pt} {F G : Finset Edge}

theorem ULHC.corners_mem {c : Pt} (hc : IsCell V c) (s : Side) :
    back1 c s ∈ V ∧ front1 c s ∈ V := by sorry
