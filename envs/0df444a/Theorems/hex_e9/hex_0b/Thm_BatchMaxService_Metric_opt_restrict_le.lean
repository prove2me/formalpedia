-- Prove2me | Theorems.hex_e9.hex_0b.Thm_BatchMaxService_Metric_opt_restrict_le
-- name    : BatchMaxService.Metric.opt_restrict_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:03:11.535386+00:00
-- url     : https://prove2.me/theorems/e90b81f7-81ba-5996-8ba1-31b8f888347b
-- title:
--   Removing requests cannot increase the offline optimum
-- statement:
--   Let $I$ be an input and let $S$ be a subset of its request identities. Let $I|_S$ be the input with the same initial site, arrival times and locations, whose request set is $S$. Then
--   $$\mathrm{OPT}(I|_S)\le\mathrm{OPT}(I).$$
--
--   An elective schedule for $I$ serves $I|_S$ by following the same walks at the same times and omitting the other requests; each batch delay can only decrease. This is Remark 3.5, used for each color class in Corollary 3.4.
-- source:
--   Lu, Ren, Liu, Tang, Online Service with Per-Batch Maximum Delays, STOC 2027 submission #218, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/218.pdf, Remark 3.5 and proof of Corollary 3.4 (printed p. 8)

import Mathlib
import Definitions.hex_cc.hex_41.Def_BatchMaxService_Metric_RequestInput

namespace BatchMaxService.Metric

/-- Remark 3.5: removing requests cannot increase the offline optimum. -/
theorem opt_restrict_le {n : ℕ} [MetricSpace (Fin n)] (I : RequestInput n) (S : Finset ℕ)
    (hS : S ⊆ I.ids) :
    OPT (⟨I.start, S, I.arrival, I.location, fun q hq => I.arrival_nonneg q (hS hq)⟩ :
      RequestInput n) ≤ OPT I := by sorry

end BatchMaxService.Metric
