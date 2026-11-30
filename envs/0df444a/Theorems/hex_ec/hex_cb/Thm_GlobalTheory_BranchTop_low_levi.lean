-- Prove2me | Theorems.hex_ec.hex_cb.Thm_GlobalTheory_BranchTop_low_levi
-- name    : GlobalTheory.BranchTop.low_levi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T20:06:46.206783+00:00
-- url     : https://prove2.me/theorems/eccb1090-4f22-53ff-8394-ac6da30dc2c2
-- title:
--   Branch Top: low levi
-- statement:
--   The Branch Top construction uses the low levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L73-L74

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_ef.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCommutatorActionInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BranchTop
open Formalism.BasicNotions.TH
variable {R S : ℕ}
variable (r₀ : Fin R) (s₀ : Fin S)

theorem GlobalTheory.BranchTop.low_levi : ∀ a k b, lowP r₀ s₀ a k → leviP r₀ s₀ k b → lowP r₀ s₀ a b := by sorry
