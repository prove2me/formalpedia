-- Prove2me | Theorems.hex_fb.hex_bd.Thm_GlobalTheory_GelfValSym_w_mulVec
-- name    : GlobalTheory.GelfValSym.w_mulVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:47:44.724425+00:00
-- url     : https://prove2.me/theorems/fbbd72eb-0656-51fc-b7ef-c6662d31832e
-- title:
--   Gelf Val Sym: w mul Vec
-- statement:
--   The Gelf Val Sym construction uses the w mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandValuesShift.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandValuesShift.lean#L78-L80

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

theorem GlobalTheory.GelfValSym.w_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n) (a : Fin n) :
    (M *ᵥ (Pi.single p 1 - Pi.single q 1 : Fin n → ℂ)) a = M a p - M a q := by sorry
