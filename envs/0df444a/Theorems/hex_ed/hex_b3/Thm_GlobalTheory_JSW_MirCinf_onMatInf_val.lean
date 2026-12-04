-- Prove2me | Theorems.hex_ed.hex_b3.Thm_GlobalTheory_JSW_MirCinf_onMatInf_val
-- name    : GlobalTheory.JSW.MirCinf.onMatInf_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:42:13.308114+00:00
-- url     : https://prove2.me/theorems/edb35b1d-ef81-5234-a190-d8a6c9c44a54
-- title:
--   Mir Cinf: on Mat Inf val
-- statement:
--   The Mir Cinf construction uses the on Mat Inf val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OnMatInfOfIsUnit.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OnMatInfOfIsUnit.lean#L68-L70

import Mathlib
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep
open scoped FourierTransform ContDiff
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf
open GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.JSW.MirCinf.onMatInf_val (W : GL (Fin n) (Cinf E) → ℂ) (g : GL (Fin n) (Cinf E)) :
    onMatInf W (g : Matrix (Fin n) (Fin n) (Cinf E)) = W g := by sorry
