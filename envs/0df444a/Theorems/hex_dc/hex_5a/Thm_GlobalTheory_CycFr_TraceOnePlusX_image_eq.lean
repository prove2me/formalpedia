-- Prove2me | Theorems.hex_dc.hex_5a.Thm_GlobalTheory_CycFr_TraceOnePlusX_image_eq
-- name    : GlobalTheory.CycFr.TraceOnePlusX.image_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:46.911557+00:00
-- url     : https://prove2.me/theorems/dc5abd11-505f-5204-8616-d3594be997ba
-- title:
--   Trace One Plus X: image eq
-- statement:
--   The Trace One Plus X construction uses the image eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AssociatedTraceAndLvlDvd.lean#L55-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AssociatedTraceAndLvlDvd.lean#L55-L63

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

theorem GlobalTheory.CycFr.TraceOnePlusX.image_eq (D : Finset ℤ_[l]ˣ) (hl : l ≠ 2) (hc : D.card = l - 1)
    (hD : ∀ δ ∈ D, IsOfFinOrder δ) :
    D.image (fun δ : ℤ_[l]ˣ => PadicInt.toZMod (δ : ℤ_[l])) = Finset.univ.erase 0 := by sorry
