-- Prove2me | Theorems.hex_ec.hex_ac.Thm_MindUpload_OmissionQuota_exactAllButOneVerificationQuota
-- name    : MindUpload.OmissionQuota.exactAllButOneVerificationQuota
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T06:46:28.630222+00:00
-- url     : https://prove2.me/theorems/ecac7a51-90b2-5e5b-8095-e8e765eb105d
-- title:
--   Exact domain quotas when each distributed job omits one verifier
-- statement:
--   A distributed synthetic computation has $M$ interchangeable jobs and a finite set $I$ of verifier domains. On each job, exactly one domain is omitted and every other domain contributes one verification. Any domain may be omitted on any job. Give each domain $i$ a lower participation quota $\ell_i$ and an upper capacity $u_i$ across the batch, both nonnegative integers. The policy distinguishes domains rather than duplicate reports from the same domain.
--
--   Prove that a schedule exists exactly when
--   $$
--   \ell_i\le \min(M,u_i)\ \text{for all }i,
--   \qquad
--   \sum_i (M-u_i)_+\le M\le \sum_i (M-\ell_i)_+,
--   $$
--   where $(x)_+=\max(0,x)$. The Lean model records the number of jobs omitting each domain; these counts can be assigned to the interchangeable jobs in any order. In particular, a surplus of devices in one domain cannot compensate for an individual's lower quota exceeding the number of jobs. This is a whole-batch feasibility test assuming uniform eligibility, not evidence that domains fail independently, that a verification is correct, or that runtimes meet a deadline.
-- source:
--   https://mind-upload.com/projects/distributed/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators
namespace MindUpload.OmissionQuota

theorem exactAllButOneVerificationQuota
    {I : Type*} [Fintype I] [DecidableEq I] (M : ℕ) (l u : I → ℕ) :
    (∃ omissions : I → ℕ, (∑ i, omissions i) = M ∧
      ∀ i, omissions i ≤ M ∧ l i ≤ M-omissions i ∧ M-omissions i ≤ u i) ↔
    (∀ i, l i ≤ min M (u i)) ∧
      (∑ i, (M-u i)) ≤ M ∧ M ≤ ∑ i, (M-l i) := by sorry

end MindUpload.OmissionQuota
