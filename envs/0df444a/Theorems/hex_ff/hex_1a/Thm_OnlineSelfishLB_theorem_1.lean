-- Prove2me | Theorems.hex_ff.hex_1a.Thm_OnlineSelfishLB_theorem_1
-- name    : OnlineSelfishLB.theorem_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:04:11.183125+00:00
-- url     : https://prove2.me/theorems/ff1a272c-a0e9-5ae7-8f7c-b7085d4d2882
-- title:
--   Theorem 1: two-sided truthful polynomial-time online mechanism with ratio O(log m) for the makespan
-- statement:
--   There are an absolute constant $C>0$, a randomized online mechanism $F_m$ for every number $m$ of related machines, and two programs of the log-cost rational RAM with constants $C_t,K$ such that: the programs implement every $F_m$ in expected bit time $C_t(|\text{input}|+1)^K$ on positive rational reports (placement and fee of each arriving job; machine payments after the last job); and for every $m\ge1$, $F_m$ is valid, machine-side truthful and job-side truthful in expectation (machines report speeds once, jobs report sizes on arrival, each job's placement law and fee depend only on the speeds, the sizes so far and the earlier outcomes), and for every positive speed vector and every finite sequence of positive job sizes, under truthful reports, the expected makespan is at most $C(\log_2m+1)\cdot\mathrm{OPT}$ and the makespan is at most $C(\log_2m+1)\cdot\mathrm{OPT}$ with probability at least $1-1/m^2$.
--
--   Differences from the source:
--   - reading: 'there exists a mechanism' that is O(log m)-competitive → ∃ C > 0 and one family F m (a mechanism for every m) chosen before m; reason: O(·) is a constant independent of m and the instance; the mechanism takes m as input, so one family serves every m
--   - reading: O(log m) → C·(log₂ m + 1) with C chosen before m and the instance; reason: at m = 1 the literal O(log m) = 0 is false (one machine: objective = OPT > 0); for m ≥ 2, log₂ m ≤ log₂ m + 1 ≤ 2 log₂ m, so no instance with m ≥ 2 changes
--   - reading: 'with high probability' → with probability at least 1 − 1/m²; reason: the proof cites Lemma 7, which gives 1 − 1/m² (p. 16)
--   - reading: 'randomized polynomial (time) mechanism' (no machine model named) → IsPolyTimeImpl F Pa Pp Ct K: two programs of the published log-cost rational RAM BlottoFPTAS.Main.BitRAM implement every F m on positive rational reports (arrival: machine with law alloc and a fee with mean fee; payments with mean pay), halting a.s., expected bit cost ≤ Ct·(|input|+1)^K; reason: the paper fixes no machine; platform precedent TIESharp.Supplement.theorem_1_3; m is part of the input, as in the paper's running-time discussion (pp. 16–17)
--   - encoding: random fees Q_j and payments P_i → the expected fee / expected payment (JobFee, MachinePay); reason: agents are risk-neutral (footnote 6, p. 3): utilities depend only on expectations
--   - reading: job j's completion time F_j and unit processing time with speeds s_i → computed with the reported speeds b_i; reason: the job sees the reported speeds; they are the true speeds when machines are truthful, which is the two-sided setting
--   - reading: 'after knowing the current load of every machine at its arrival' → every history: every positive report history pre and every outcome history past, including histories of probability zero; reason: the paper quantifies over the current state; Lemma 18 says 'given any current makespan C_i^(j)'
--   - encoding: m machines with private speeds s_i > 0, jobs with sizes p_j > 0 (model, p. 4) → machines Fin m with 0 < m, jobs Fin n (0-based); hypotheses ∀ i, 0 < s i and ∀ j, 0 < p j; reason: Lean convention for the model's domain; p_1 = 0 is outside the model (Algorithm 1's doubling loop would not terminate)
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Theorem 1, p. 7

import Mathlib
import Definitions.hex_07.hex_25.Def_OnlineSelfishLB_Mechanism
import Definitions.hex_a1.hex_06.Def_OnlineSelfishLB_PolyTime

namespace OnlineSelfishLB

open BlottoFPTAS.Main.BitRAM

/-- **Theorem 1** (Wang, Xu and Zhang, *Online Selfish Load Balancing*, arXiv:2412.20711v3,
Theorem 1, p. 7; Main Result and Extended Result I, pp. 2–3). For online two-sided selfish
scheduling with makespan minimization, there exists a randomized polynomial mechanism that is
two-sided truthful and yields a competitive ratio of `O(log m)` both in expectation and with high
probability.

There are an absolute constant `C > 0`, a randomized online mechanism `F m` for every number `m` of
related machines, two programs of the log-cost rational RAM and constants `Ct, K` such that:
the programs implement every `F m` in expected bit time `Ct · (|input| + 1)^K` on positive rational
reports (job placement and fee on each arrival; machine payments after the last job); and for every
`m ≥ 1`, `F m` is valid, machine-side truthful and job-side truthful in expectation, and for every
positive speed vector and every finite sequence of positive job sizes, under truthful reports, the
expected makespan is at most `C · (log₂ m + 1) · OPT` and the makespan is at most
`C · (log₂ m + 1) · OPT` with probability at least `1 − 1/m²`.

**Formalization Note.**
* Online-ness is in the type `OnlineAlg`: job `j`'s placement law and fee depend only on the
  reported speeds, the sizes of jobs `0, …, j` and the earlier outcomes; payments are made after
  the last job.
* Truthfulness is defined through expected utilities with the mechanism's own fees and payments
  (`MachineTruthful`, `JobTruthful`), not through monotonicity.
* `O(log m)` is `C · (log₂ m + 1)` with `C` absolute (chosen before `m` and the instance): at
  `m = 1` the literal `O(log m) = 0` is false, and for `m ≥ 2` `log₂ m + 1 ≤ 2 log₂ m`.
  "With high probability" is `1 − 1/m²` (Lemma 7, which the proof cites, p. 16).
* "Polynomial" is polynomial expected bit time on the published `BlottoFPTAS.Main.BitRAM`
  (`IsPolyTimeImpl`), on rational reports, with `m` part of the input; one mechanism family and
  one pair of programs serve every `m`.
* Under truthful reports the reported speeds are the true speeds `s`; `OPT = optMakespan s p`. -/
theorem theorem_1 :
    ∃ C : ℝ, 0 < C ∧ ∃ (F : (m : ℕ) → Mechanism m) (Pa Pp : Program) (Ct K : ℕ),
      IsPolyTimeImpl F Pa Pp Ct K ∧
      ∀ m : ℕ, 0 < m →
        IsValid (F m).alg ∧ MachineTruthful (F m).alg (F m).pay ∧
          JobTruthful (F m).alg (F m).fee ∧
          ∀ (n : ℕ) (s : Fin m → ℝ) (p : Fin n → ℝ), (∀ i, 0 < s i) → (∀ j, 0 < p j) →
            expObj (F m).alg s p (fun ω => makespan (completion s p ω)) ≤
                C * (Real.logb 2 m + 1) * optMakespan s p ∧
              1 - 1 / (m : ℝ) ^ 2 ≤
                probEvent (F m).alg s p (fun ω => makespan (completion s p ω) ≤
                  C * (Real.logb 2 m + 1) * optMakespan s p) := by sorry

end OnlineSelfishLB
