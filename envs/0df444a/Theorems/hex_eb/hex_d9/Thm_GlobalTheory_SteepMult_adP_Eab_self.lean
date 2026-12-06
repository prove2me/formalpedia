-- Prove2me | Theorems.hex_eb.hex_d9.Thm_GlobalTheory_SteepMult_adP_Eab_self
-- name    : GlobalTheory.SteepMult.adP_Eab_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:20:11.852486+00:00
-- url     : https://prove2.me/theorems/ebd9a0d9-9a15-599c-99f0-d6f8d7f84672
-- title:
--   Steep Mult: ad P Eab self
-- statement:
--   The Steep Mult construction uses the ad P Eab self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorActionWeightDecomposition.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorActionWeightDecomposition.lean#L7-L13

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_fe.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionWeightDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult

theorem GlobalTheory.SteepMult.adP_Eab_self {R S : ℕ} (c : Ix R S) (y x : NC R S) :
    adP (Eab c c) y x = if x = y then ((if y.1.1 = c then 1 else 0) - (if y.1.2 = c then 1 else 0) : ℂ) else 0 := by sorry
