-- Prove2me | Theorems.hex_ff.hex_9a.Thm_GlobalTheory_tilt_orth_of_untilt_orth
-- name    : GlobalTheory.tilt_orth_of_untilt_orth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:49:36.186648+00:00
-- url     : https://prove2.me/theorems/ff9add0e-de0a-5d6f-8eeb-abee532fc998
-- title:
--   Global Theory: tilt orth of untilt orth
-- statement:
--   The Global Theory construction uses the tilt orth of untilt orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltOrthOfUntiltOrth.lean#L10-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltOrthOfUntiltOrth.lean#L10-L67

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_a2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltSumSubLeStatement
import Definitions.hex_20.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesHasSumBoundFrobenius
import Definitions.hex_b4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltOrthOfUntiltOrth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
open GlobalTheory

theorem GlobalTheory.tilt_orth_of_untilt_orth : ∀ (l : ℕ) [Fact l.Prime] (h : ℕ) (m : Fin h → Fl l), (∀ i j, ‖sh (m i)‖ < l * ‖sh (m j)‖) →
    (∀ (c : Fin h → ℚ_[l]) (j : Fin h), ‖c j‖ * ‖sh (m j)‖ ≤ ‖∑ i, algebraMap ℚ_[l] ℂ_[l] (c i) * sh (m i)‖) →
    ∀ (c : Fin h → ℤ) (j : Fin h), ¬ (l : ℤ) ∣ c j → ‖sh (m j)‖ ≤ ‖sh (∑ i, (c i : Fl l) * m i)‖ := by sorry
