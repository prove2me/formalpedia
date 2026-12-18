-- Prove2me | Theorems.hex_ee.hex_31.Thm_StationaryBipMatching_slot_disc_bound_limit
-- name    : StationaryBipMatching.slot_disc_bound_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:06:47.950065+00:00
-- url     : https://prove2.me/theorems/ee31e042-78a6-54d0-8ce3-0cef1fce7b5a
-- title:
--   The discrete bound converges to $\Phi_j$
-- statement:
--   Fix rates $\lambda_i, \mu_i, \gamma_k > 0$ and kept edges $E$. For every $\varepsilon > 0$ there are a number of slots $L \ge 1$, a horizon $S > 0$ and an $N_0$ with the following property. For every $N \ge N_0$ the step $h = S/N$ satisfies
--   $$h\nu_i \le 1 \quad\text{and}\quad (N+1)h\lambda_i \le 2L \qquad \text{for all } i,$$
--   and, for every online type $j$,
--   $$\mathtt{slotDiscBound}\ L\ (S/N)\ N\ j \le \Phi_j + \varepsilon.$$
--
--   The $\mathrm{TOP}$ slots are independent two-state chains with explicit transition probabilities. As $h \to 0$, $L \to \infty$ and $S \to \infty$, their one-time and two-time laws converge to those of stationary $M/M/\infty$ queues, and the discrete sums converge to the integrals that define $\Phi_j$.
-- source:
--   AmaniHamedani, Aouad, Pollner, Saberi, Improved Approximations for Stationary Bipartite Matching: Beyond Probabilistic Independence, arXiv:2411.08218v1, Lemma 3.11 (p. 15) and the binary-queue limit of Appendix D.3.1; Claim 3.12 and the two-time law of $M/M/\infty$ queues

import Definitions.hex_bf.hex_97.Def_StationaryBipMatching_CMPSlot

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- The discrete bound converges to its continuous-time limit: for every `ε > 0` there are a
number of slots `L`, a horizon `S` and `N₀` such that for all `N ≥ N₀` the step `S/N` is
admissible and `slotDiscBound … L (S/N) N j ≤ cmpPhi … j + ε` for every online type `j`. -/
theorem slot_disc_bound_limit {m k : ℕ} (lam mu : Fin m → ℝ) (gam : Fin k → ℝ)
    (E : Fin m → Fin k → Prop) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    (hgam : ∀ j, 0 < gam j) (ε : ℝ) (hε : 0 < ε) :
    ∃ (L : ℕ) (S : ℝ) (N₀ : ℕ), 1 ≤ L ∧ 0 < S ∧ ∀ N : ℕ, N₀ ≤ N →
      0 < (N : ℝ) ∧ (∀ i, S / N * cmpNu mu gam E i ≤ 1) ∧
      (∀ i, ((N : ℝ) + 1) * (S / N) * lam i ≤ 2 * L) ∧
      ∀ j, slotDiscBound lam mu gam E L (S / N) N j ≤ cmpPhi lam mu gam E j + ε := by sorry

end StationaryBipMatching
