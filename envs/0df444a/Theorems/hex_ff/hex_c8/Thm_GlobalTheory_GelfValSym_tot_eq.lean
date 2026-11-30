-- Prove2me | Theorems.hex_ff.hex_c8.Thm_GlobalTheory_GelfValSym_tot_eq
-- name    : GlobalTheory.GelfValSym.tot_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:47:53.971628+00:00
-- url     : https://prove2.me/theorems/ffc87544-3599-5167-ab0e-1ff945bb2f18
-- title:
--   Gelf Val Sym: tot eq
-- statement:
--   The Gelf Val Sym construction uses the tot eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandValuesShift.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandValuesShift.lean#L8-L10

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_be.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandValuesShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.GelfValSym

theorem GlobalTheory.GelfValSym.tot_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∑ a, ∑ b, M a b = (fun _ => (1 : ℂ)) ⬝ᵥ (M *ᵥ fun _ => (1 : ℂ)) := by sorry
