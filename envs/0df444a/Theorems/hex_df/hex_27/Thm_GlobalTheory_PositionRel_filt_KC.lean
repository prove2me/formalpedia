-- Prove2me | Theorems.hex_df.hex_27.Thm_GlobalTheory_PositionRel_filt_KC
-- name    : GlobalTheory.PositionRel.filt_KC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:43:55.20528+00:00
-- url     : https://prove2.me/theorems/df27c3b6-0194-5116-a4e3-54fcb75aa81b
-- title:
--   Position Rel: filt KC
-- statement:
--   The Position Rel construction uses the filt KC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L119-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L119-L139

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

theorem GlobalTheory.PositionRel.filt_KC (hlie : IsLieAct act) (hN : KStable act N) {Z : Mat R S} (hZ : IsKC Z) {m : ℕ} :
    ∀ v ∈ filt act N m, act Z v ∈ filt act N m := by sorry
