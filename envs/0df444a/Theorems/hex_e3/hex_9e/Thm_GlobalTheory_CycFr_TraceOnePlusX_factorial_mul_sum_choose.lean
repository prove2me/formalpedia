-- Prove2me | Theorems.hex_e3.hex_9e.Thm_GlobalTheory_CycFr_TraceOnePlusX_factorial_mul_sum_choose
-- name    : GlobalTheory.CycFr.TraceOnePlusX.factorial_mul_sum_choose
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:43.886152+00:00
-- url     : https://prove2.me/theorems/e39e06be-d95f-5425-82ae-9413111591b4
-- title:
--   Trace One Plus X: factorial mul sum choose
-- statement:
--   The Trace One Plus X construction uses the factorial mul sum choose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AssociatedTraceAndLvlDvd.lean#L108-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AssociatedTraceAndLvlDvd.lean#L108-L116

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedTraceAndLvlDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.CycFr
open GlobalTheory GlobalTheory.CycFr GlobalTheory.CycFr.TraceOnePlusX
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CycFr.TraceOnePlusX.factorial_mul_sum_choose (D : Finset ℤ_[l]ˣ) (hl : l ≠ 2) (hc : D.card = l - 1)
    (hD : ∀ δ ∈ D, IsOfFinOrder δ) (k : ℕ) (hk : k ≠ 0) (hk2 : k < l) :
    (k.factorial : ℤ_[l]) * ∑ δ ∈ D, Ring.choose (δ : ℤ_[l]) k =
      ((l - 1 : ℕ) : ℤ_[l]) * (descPochhammer ℤ_[l] k).coeff (l - 1) := by sorry
