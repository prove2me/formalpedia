-- Prove2me | Theorems.hex_fe.hex_f2.Thm_MindUpload_CountReplicates_exactThreeBoundedCountMoments
-- name    : MindUpload.CountReplicates.exactThreeBoundedCountMoments
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:38:37.064604+00:00
-- url     : https://prove2.me/theorems/fef2f7da-6465-5def-842c-9cded2d26635
-- title:
--   Exact raw-count compatibility of two moments from three bounded replicates
-- statement:
--   OpenRI motivates checking whether reported summaries could have come from the same underlying records. Consider a synthetic three-replicate count experiment, for instance three repeated quality-control runs with the same known capacity. Only the exact sum $S$ and sum of squares $Q$ remain; equivalently the exact mean and sample variance can determine these totals. Does there exist an unordered triple of integer counts between $0$ and $U$ with these moments?
--
--   Prove that this is equivalent to the existence of an integer $m$ in $[0,U]$ for which $2(Q-m^2)-(S-m)^2$ is a nonnegative perfect square, with nonnegative square root $d$ satisfying $d\le S-3m$, $d\le 2U-S+m$, and $S-m-d$ even. Thus testing candidate minima suffices, without looping over all triples. This is a consistency check for exact synthetic summaries, not a claim that raw data are unique or that the reports are scientifically valid. Rounded summaries are outside the scope of this problem.
-- source:
--   https://mind-upload.com/projects/openri/

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MindUpload.CountReplicates

theorem exactThreeBoundedCountMoments (U S Q : ℤ) :
    (∃ x y z : ℤ, 0 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ U ∧
      x + y + z = S ∧ x^2 + y^2 + z^2 = Q) ↔
    (∃ m d : ℤ, 0 ≤ m ∧ m ≤ U ∧ 0 ≤ d ∧ d ≤ S - 3*m ∧
      d ≤ 2*U - S + m ∧ 2 ∣ S - m - d ∧
      d^2 = 2*(Q - m^2) - (S - m)^2) := by sorry

end MindUpload.CountReplicates
