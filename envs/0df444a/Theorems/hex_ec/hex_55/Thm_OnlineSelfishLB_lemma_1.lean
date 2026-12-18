-- Prove2me | Theorems.hex_ec.hex_55.Thm_OnlineSelfishLB_lemma_1
-- name    : OnlineSelfishLB.lemma_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:56:58.633406+00:00
-- url     : https://prove2.me/theorems/ec555ea0-bbc3-52db-b33b-c6896af5a503
-- title:
--   Lemma 1 (Archer–Tardos, online): machine-side implementable iff machine-side monotone
-- statement:
--   For every number $m$ of related machines and every randomized online algorithm $A$ whose allocations are probability vectors on positive reports: $A$ is machine-side implementable (some machine payments make reporting the true speed maximize every machine's expected utility $E[P_i]-E[L_i]/s_i$, for every positive report of the others and every positive job sequence) if and only if $A$ is machine-side monotone (raising one machine's positive reported speed never decreases its expected load).
--
--   Differences from the source:
--   - encoding: a (randomized) online algorithm → OnlineAlg m: the law alloc b j pre past of job j's machine from the reported speeds, the reports of jobs 0..j and the earlier outcomes, with IsValid (probability vectors on positive reports); reason: online-ness (no dependence on later jobs) is enforced by the type; a randomized algorithm is exactly such a family of conditional laws
--   - encoding: random fees Q_j and payments P_i → the expected fee / expected payment (JobFee, MachinePay); reason: agents are risk-neutral (footnote 6, p. 3): utilities depend only on expectations
--   - reading: 'implementable' (payments exist) → ∃ pay : MachinePay m with MachineTruthful A pay; no sign or individual-rationality condition on payments; reason: the paper states none (p. 5); the Archer–Tardos payments are one witness
--   - reading: Archer–Tardos (offline) quoted for online algorithms → the online model: payments after the last job, allocation laws online; reason: the paper asserts the online version (p. 5, citing Li et al.)
--   - encoding: m machines with private speeds s_i > 0, jobs with sizes p_j > 0 (model, p. 4) → machines Fin m with 0 < m, jobs Fin n (0-based); hypotheses ∀ i, 0 < s i and ∀ j, 0 < p j; reason: Lean convention for the model's domain; p_1 = 0 is outside the model (Algorithm 1's doubling loop would not terminate)
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Lemma 1, p. 5

import Mathlib
import Definitions.hex_07.hex_25.Def_OnlineSelfishLB_Mechanism

namespace OnlineSelfishLB

/-- **Lemma 1 (Archer and Tardos)** (Wang, Xu and Zhang, *Online Selfish Load Balancing*,
arXiv:2412.20711v3, Lemma 1, p. 5). A (randomized) online algorithm is machine-side implementable
if and only if it is machine-side monotone.

**Formalization Note.** `A` is any randomized online algorithm on `m` related machines whose
allocations are probability vectors on positive reports (`IsValid`). Machine-side implementable:
some machine payments `pay b n p i` (expected payment after the last job, depending on all reports)
make reporting the true speed maximize `E[P_i] − E[L_i]/s_i` for every positive report of the others
and every positive size sequence. Machine-side monotone (Definition 1): raising one machine's
positive reported speed does not decrease its expected load. No individual rationality or sign
condition is imposed on payments (the paper states none). The online version is the one the paper
asserts (p. 5, citing Li et al.). -/
theorem lemma_1 {m : ℕ} (A : OnlineAlg m) (hA : IsValid A) :
    MachineImplementable A ↔ MachineMonotone A := by sorry

end OnlineSelfishLB
