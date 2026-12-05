-- Prove2me | Theorems.hex_ed.hex_5f.Thm_GlobalTheory_SteepMult_Filt_sameBlock_trans
-- name    : GlobalTheory.SteepMult.Filt.sameBlock_trans
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:20:11.534771+00:00
-- url     : https://prove2.me/theorems/ed5f81e3-19c8-53ab-9e9b-74054c939484
-- title:
--   Filt: same Block trans
-- statement:
--   The Filt construction uses the same Block trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStableAndIncreasing.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStableAndIncreasing.lean#L13-L14

import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_13.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStableAndIncreasing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
noncomputable section
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.Filt
variable {R S : ℕ}

theorem GlobalTheory.SteepMult.Filt.sameBlock_trans {a b c : Ix R S} (h₁ : sameBlock a b) (h₂ : sameBlock b c) : sameBlock a c := by sorry
