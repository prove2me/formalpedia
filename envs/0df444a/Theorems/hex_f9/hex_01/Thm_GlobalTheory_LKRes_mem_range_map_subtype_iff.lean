-- Prove2me | Theorems.hex_f9.hex_01.Thm_GlobalTheory_LKRes_mem_range_map_subtype_iff
-- name    : GlobalTheory.LKRes.mem_range_map_subtype_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:25:26.435681+00:00
-- url     : https://prove2.me/theorems/f901aa4e-5207-5a8b-9715-9b748af76702
-- title:
--   LKRes: mem range map subtype iff
-- statement:
--   The LKRes construction uses the mem range map subtype iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlPiEquivSymmContinuous.lean#L16-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlPiEquivSymmContinuous.lean#L16-L47

import Mathlib
import Definitions.hex_37.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ShiftTw
import Definitions.hex_0b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlPiEquivSymmContinuous
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKRes
open GlobalTheory GlobalTheory.LKRes

theorem GlobalTheory.LKRes.mem_range_map_subtype_iff {T : Type} [CommRing T] (n : ℕ) (A : Subring T) (g : GL (Fin n) T) :
    g ∈ (GeneralLinearGroup.map (n := Fin n) A.subtype).range ↔
      (∀ a b, (g : Matrix (Fin n) (Fin n) T) a b ∈ A) ∧
        (∀ a b, ((g⁻¹ : GL (Fin n) T) : Matrix (Fin n) (Fin n) T) a b ∈ A) := by sorry
