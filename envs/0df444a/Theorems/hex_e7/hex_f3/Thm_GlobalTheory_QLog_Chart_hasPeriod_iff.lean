-- Prove2me | Theorems.hex_e7.hex_f3.Thm_GlobalTheory_QLog_Chart_hasPeriod_iff
-- name    : GlobalTheory.QLog.Chart.hasPeriod_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:01:14.333517+00:00
-- url     : https://prove2.me/theorems/e7f3fb68-9cb9-551f-9633-22dd1ad15a76
-- title:
--   Chart: has Period iff
-- statement:
--   The Chart construction uses the has Period iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EqZeroOfForallPowDvd.lean#L216-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EqZeroOfForallPowDvd.lean#L216-L225

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries TensorProduct
open GlobalTheory GlobalTheory.QLog
open GlobalTheory.Katz GlobalTheory.PDivGroup GlobalTheory.Sandwich
open GlobalTheory.QLog.Chart
variable {p : ℕ} {O B Q : Type} [CommRing O] [CommRing B] [CommRing Q] {G : PDivGroup p O} {d : ℕ}
  (c : _root_.GlobalTheory.QLog.Chart G d)

theorem GlobalTheory.QLog.Chart.hasPeriod_iff [Algebra B Q] {θ : B →+* O} (h : IsFrame p Q θ) (t : G.Tate)
    (f : MvPowerSeries (Fin d) Q) (y : B) :
    c.HasPeriod θ t f y ↔ ∀ (n : ℕ) (z : Fin d → B), (∀ i, θ (z i) = t.pt n (c.x n i)) →
      ∃ q : Q, HasVal p z f q ∧ ∃ b : B, (p : Q) ^ n * q = algebraMap B Q (y + p ^ n * b) := by sorry
