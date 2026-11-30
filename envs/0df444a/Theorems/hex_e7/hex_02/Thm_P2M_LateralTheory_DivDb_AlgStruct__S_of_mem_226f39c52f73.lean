-- Prove2me | Theorems.hex_e7.hex_02.Thm_P2M_LateralTheory_DivDb_AlgStruct__S_of_mem_226f39c52f73
-- name    : P2M_LateralTheory_DivDb_AlgStruct__S_of_mem_226f39c52f73
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:49:41.933449+00:00
-- url     : https://prove2.me/theorems/e702c442-c266-545c-b744-5aa74c237f2d
-- title:
--   P2 M Lateral Theory Div Db Alg Struct  S of mem 226f39c52f73: P2 M Lateral Theory Div Db Alg Struct  S of mem 226f39c52f73
-- statement:
--   The P2 M Lateral Theory Div Db Alg Struct  S of mem 226f39c52f73 construction uses the P2 M Lateral Theory Div Db Alg Struct  S of mem 226f39c52f73 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/AlgStruct2.lean#L95-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/AlgStruct2.lean#L95-L118

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_e8.hex_1b.Def_Development_EtaleCohomology_DivisorCycles_AlgStruct2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb
open LateralTheory.DivDb.AlgStruct₂
variable {C : Type} [Field C] {N n : ℕ} {p : Fin n → Mat C N}
variable {g : Submodule C (Mat C N)}

theorem P2M_LateralTheory_DivDb_AlgStruct__S_of_mem_226f39c52f73 (hp : Sys p) (hoff : ∀ Y ∈ g, ∀ i j, i ≠ j → p i * Y * p j ∈ g)
    (hdiag : ∀ Y ∈ g, (∀ i, Y * p i = p i * Y) → ∀ i, ∃ c : C, Y * p i = c • p i)
    {Y : Mat C N} (hY : Y ∈ g) : Y ∈ S p g := by sorry

alias «LateralTheory».«DivDb».«AlgStruct₂».«S_of_mem» := P2M_LateralTheory_DivDb_AlgStruct__S_of_mem_226f39c52f73
