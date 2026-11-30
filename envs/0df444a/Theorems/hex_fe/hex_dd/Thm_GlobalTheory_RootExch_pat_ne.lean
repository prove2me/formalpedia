-- Prove2me | Theorems.hex_fe.hex_dd.Thm_GlobalTheory_RootExch_pat_ne
-- name    : GlobalTheory.RootExch.pat_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:58:07.675005+00:00
-- url     : https://prove2.me/theorems/fedd232a-2d30-5494-bcfc-f0d84e7fccf2
-- title:
--   Root Exch: pat ne
-- statement:
--   The Root Exch construction uses the pat ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhIUnionTrans.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhIUnionTrans.lean#L15-L19

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PatternGroupSubgroupOrderCharacterStatement
import Definitions.hex_77.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotypicTraceEqOfOneDoubleCosetStatement
import Definitions.hex_6f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhIUnionTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.RootExch
variable {g : ℕ} [Fact g.Prime] {N : ℕ}

theorem GlobalTheory.RootExch.pat_ne {Φ : Fin N → Fin N → Prop} {M : Mt g N} (hM : InPat Φ M) {a b : Fin N} (h : M a b ≠ 0) :
    a = b ∨ Φ a b := by sorry
