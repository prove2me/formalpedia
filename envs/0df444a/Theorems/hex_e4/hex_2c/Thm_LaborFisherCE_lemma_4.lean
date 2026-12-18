-- Prove2me | Theorems.hex_e4.hex_2c.Thm_LaborFisherCE_lemma_4
-- name    : LaborFisherCE.lemma_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:47:29.914789+00:00
-- url     : https://prove2.me/theorems/e42c062e-1722-571c-829e-c48c0a203ea2
-- title:
--   Lemma 4 — with λ = 1 − 0.09k⁻⁴ each iteration of Algorithm 1 shrinks the potential by the factor 1 − 0.01k⁻⁷
-- statement:
--   Let the linear labor market satisfy the standing assumptions, Assumption 1 and Section 4's integrality of $B$ and $E$, and run Algorithm 1 with any threshold $\varepsilon>0$ and $\lambda=1-0.09k^{-4}$. In every run, for every iteration $t$: $\phi_{t+1}\le(1-0.01k^{-7})\,\phi_t$. Here $\phi_t=\sum_\ell(\bar\Delta^t_\ell)^2$ is the potential at the $t$-th Step-1 test.
--
--   Differences from the source:
--   - encoding: Algorithm 1 with its nondeterministic choices ('there exists i, ℓ, ℓ′', ties in argmax) → the transition relation `Step M ε lam` from `AlgState.init M`; the claim holds for every reachable state (every run); reason: a nondeterministic algorithm is the set of its runs; each transition is one printed step
--   - encoding: ϕ_t = Σ_ℓ (Δ̄^t_ℓ)², Δ̄^t the surplus at the beginning of iteration t → potential s = Σ_ℓ Δ_ℓ(s)² at the state s of the run with phase = check and iter = t; reason: Step 6 records Δ̄ := Δ at that state
--   - generalization: for every iteration t (ϕ_{t+1} at the beginning of iteration t + 1) → for every two consecutive Step-1 tests of a run, including the last test, at which the run returns; reason: the printed claim needs iteration t + 1 to start; the Lean claim also bounds the potential at the returning test and specializes to the printed one
--   - reading: λ = 1 − 0.09k⁻⁴, ε unspecified → λ = lamStar k, every ε > 0; reason: Lemma 4 does not depend on ε
--   - reading: Assumption 1 not repeated in the statement → hypothesis `M.Assumption1` (and v, c ≥ 0 from Definition 1); reason: p. 9: 'we will assume that they hold throughout the paper'; without it equilibrium prices may vanish and the ratios v/p, log c are undefined
--   - reading: Section 4 standing assumption: budgets and earning requirements integral (p. 11), not repeated in the statement → hypothesis `M.IntegralEndowments`; reason: p. 11: 'Without loss of generality, we assume all budgets … and earning requirements … are integral'
--   - reading: n users, m workers, k tasks; B_i > 0, E_j > 0, Σ B_i = Σ E_j (Section 2, pp. 8–9) → the standing hypothesis (`Standing`) with 0 < n, 0 < m, 0 < k, B_i > 0, E_j > 0, Σ B = Σ E; reason: the model's standing assumptions, stated once on pp. 8–9 and not repeated in the result; n, m, k ≥ 1 only excludes the empty market
--   - encoding: users [n], workers [m], tasks [k] → Fin n, Fin m, Fin k (0-based); vectors are functions on them; reason: Lean indexing convention; same instances
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, Lemma 4, p. 13

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market
import Definitions.hex_e7.hex_1d.Def_LaborFisherCE_Algorithm1

/-!
# Lemma 4 — with `λ = 1 − 0.09 k⁻⁴` every iteration of Algorithm 1 contracts the potential

Chaudhury, Kroer, Mehta, Nan and Yang, arXiv:2606.15060v1, Lemma 4, p. 13 (proof pp. 13–14).

**Formalization Note.**
* Algorithm 1 is the transition system `Step M ε (lamStar k)` (`lamStar k = 1 − 0.09/k⁴`); the
  statement holds for every run (every state reachable from the initialization) and every
  threshold `ε > 0`.
* `ϕ_t = Σ_ℓ (Δbar^t_ℓ)²` is the potential at the `t`-th Step-1 test: `s` is a state with
  `phase = check` and `iter = t`, `s'` the state of the same run (reachable from `s`) with
  `phase = check` and `iter = t + 1`; Step 6 records `Δbar^t = Δ(s)`, so `ϕ_t = potential s`.
  The statement therefore also covers the last Step-1 test of a run (the one that returns).
* Hypotheses: the standing assumptions, Assumption 1, and Section 4's integral budgets and
  earning requirements (p. 11). For `k = 1` the surplus is identically `0`, so the claim holds
  trivially; no `k ≥ 2` is added.
-/

namespace LaborFisherCE

/-- **Lemma 4** (arXiv:2606.15060v1, p. 13): with `λ = 1 − 0.09 k⁻⁴`, in every run of
Algorithm 1, `ϕ_{t+1} ≤ (1 − 0.01 k⁻⁷) ϕ_t` for every iteration `t`. -/
theorem lemma_4 {n m k : ℕ} (M : LinearMarket n m k) (hM : M.Standing) (hA : M.Assumption1)
    (hInt : M.IntegralEndowments) (ε : ℝ) (hε : 0 < ε) (s s' : AlgState n m k)
    (hs : Reachable M ε (lamStar k) s)
    (hss' : Relation.ReflTransGen (Step M ε (lamStar k)) s s')
    (hph : s.phase = Phase.check) (hph' : s'.phase = Phase.check) (hit : s'.iter = s.iter + 1) :
    potential s' ≤ (1 - 0.01 / (k : ℝ) ^ 7) * potential s := by sorry

end LaborFisherCE
