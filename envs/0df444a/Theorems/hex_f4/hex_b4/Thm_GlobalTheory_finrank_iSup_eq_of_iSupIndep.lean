-- Prove2me | Theorems.hex_f4.hex_b4.Thm_GlobalTheory_finrank_iSup_eq_of_iSupIndep
-- name    : GlobalTheory.finrank_iSup_eq_of_iSupIndep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:28:22.848472+00:00
-- url     : https://prove2.me/theorems/f4b4cc22-5494-4e53-bac9-3146c057c10c
-- title:
--   Global Theory: finrank i Sup eq of i Sup Indep
-- statement:
--   The Global Theory construction uses the finrank i Sup eq of i Sup Indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankISupEqOfISupIndep.lean#L44-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankISupEqOfISupIndep.lean#L44-L54

import Mathlib
import Definitions.hex_e7.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankISupEqOfISupIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.finrank_iSup_eq_of_iSupIndep {E W X : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (V : X → Submodule ℂ E) (V' : X → Submodule ℂ W) (hV : iSupIndep V) (hV' : iSupIndep V')
    (hd : ∀ x, Module.finrank ℂ (V x) = Module.finrank ℂ (V' x)) :
    Module.finrank ℂ (⨆ x, V x : Submodule ℂ E) = Module.finrank ℂ (⨆ x, V' x : Submodule ℂ W) := by sorry
