-- Prove2me | Theorems.hex_f8.hex_fc.Thm_GlobalTheory_PositionRel_comm_word
-- name    : GlobalTheory.PositionRel.comm_word
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:44:04.075536+00:00
-- url     : https://prove2.me/theorems/f8fc3af2-507a-5100-9fc5-05b20bfc7f11
-- title:
--   Position Rel: comm word
-- statement:
--   The Position Rel construction uses the comm word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L141-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L141-L158

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_f5.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStepFromSectionKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.PositionRel
variable {R S : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (N : Submodule ℂ V)

theorem GlobalTheory.PositionRel.comm_word (hlie : IsLieAct act) (hN : KStable act N) (x : NC R S) {m : ℕ} :
    ∀ {j : ℕ} (h : Fin j → NC R S), ∀ v ∈ filt act N m,
      act (eNC x) (word act h v) - word act h (act (eNC x) v) ∈ filt act N (m + j) := by sorry
