-- Prove2me | Theorems.hex_fd.hex_70.Thm_MindUpload_Distributed_robustReplicaDiameter_iff_majority
-- name    : MindUpload.Distributed.robustReplicaDiameter_iff_majority
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-04T17:07:28.082783+00:00
-- url     : https://prove2.me/theorems/fd70b4f9-3e93-5e8a-aad0-8a0c5f47e219
-- title:
--   Sharp worst-case ambiguity of a tolerant numerical replica quorum
-- statement:
--   A distributed numerical calculation receives one real output from each of $n$ distinct replicas. Fix a tolerance $\varepsilon\ge0$ and an integer quorum threshold $q\le n$. Call a reference value compatible with the outputs if at least $q$ replica outputs are within $\varepsilon$ of it. For a proposed real diameter bound $D$, prove that for every output vector, any two compatible reference values differ by at most $D$ if and only if
--   $$n<2q \quad\text{and}\quad 2\varepsilon\le D.$$
--   Thus a strict majority gives a best possible bound of $2\varepsilon$, whereas without a strict majority no finite uniform diameter bound exists. The conclusion is only about ambiguity among compatible scalar values; it does not guarantee that a compatible value exists or certify worker identities or accuracy against ground truth.
-- source:
--   https://mind-upload.com/projects/distributed/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

namespace MindUpload.Distributed

theorem robustReplicaDiameter_iff_majority
    (n q : ℕ) (ε D : ℝ) (he : 0 ≤ ε) (hq : q ≤ n) :
    let fits := fun (r : Fin n → ℝ) (t : ℝ) =>
      ∃ A : Finset (Fin n), q ≤ A.card ∧ ∀ i ∈ A, |r i - t| ≤ ε
    (∀ (r : Fin n → ℝ) (t u : ℝ), fits r t → fits r u → |t - u| ≤ D)
      ↔ n < 2 * q ∧ 2 * ε ≤ D := by sorry
end MindUpload.Distributed
