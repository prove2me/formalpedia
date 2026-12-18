-- Prove2me | Theorems.hex_e4.hex_c0.Thm_OptDQI_theorem_IV_7
-- name    : OptDQI.theorem_IV_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:04.327398+00:00
-- url     : https://prove2.me/theorems/e4c07b53-5c48-5a84-a229-79ee4cde1cd1
-- title:
--   Theorem IV.7 — Extended Prange needs $\exp(0.02m)$ trials on Twisted Bent Target OPI (corrected: $k\ge2$)
-- statement:
--   There is a rate $R\approx1/10$ (here: $|R-1/10|\le1/100$) such that, with
--
--   $$
--   \mu=\mu_{DQI}=\tfrac12+\sqrt{\tfrac R2\Big(1-\tfrac R2\Big)},
--   $$
--
--   the number of trials of Extended Prange's algorithm (XP) required to solve $(R,\mu)$-TBT-OPI is at least $\exp(0.02m)$.
--
--   Precisely: for every $k\ge2$, with $m=2^{2k}-1$ and $b=2k$, every choice of the twists $A_\alpha\in GL_{2k}(\mathbb F_2)$, and every XP allocation $(s_\alpha)_\alpha$ with $s_\alpha\in\{0,\dots,b\}$ and $\sum_\alpha s_\alpha\le nb$, where $n=\lceil Rm\rceil+1$ is the number of unknown coefficients of a polynomial of degree at most $\lceil Rm\rceil$ (Definition IV.5), one trial of XP, in which constraint $\alpha$ is satisfied independently with probability
--
--   $$
--   P_\alpha[s_\alpha]=\max_{\substack{C\ \text{affine},\ \operatorname{codim}C=s_\alpha}}\frac{|C\cap A_\alpha S_k|}{|C|},
--   $$
--
--   satisfies at least $\lfloor\mu m\rfloor$ constraints with probability at most $\exp(-0.02m)$. Hence the number of trials $1/\gamma$, $\gamma$ the best single-trial success probability, is at least $\exp(0.02m)$.
--
--   This is the paper's classical-hardness result: DQI reaches the fraction $\mu_{DQI}$ of satisfied constraints, while XP, the classical attack the paper analyses, needs exponentially many trials to match it.
--
--   Differences from the source:
--   - reading: "a choice of constant $R\approx1/10$" → $\exists R$ with $|R-1/10|\le1/100$; reason: the proof takes $R=n/m\approx0.10557$, which satisfies it
--   - reading: number of XP trials at least $\exp(0.02m)$ → every budget-respecting allocation has single-trial success probability at most $\exp(-0.02m)$; reason: the proof sets the number of trials to $1/\gamma$ with $\gamma$ the optimum of (A1)
--   - correction: the claim for every positive integer $k$ (Definition IV.5) → for every $k\ge2$; reason: false at $k=1$: $m=3$, $b=2$, degree at most $\lceil 3R\rceil=1$, so $n=2$ unknowns and XP budget $nb=4$; the allocation $(2,2,0)$ fixes two coordinates to points of $A_\alpha S_1$ (overlap $1$) and $t=\lfloor 3\mu\rfloor=2$, so one trial succeeds with probability $1>e^{-0.06}$. For $k=2,3$ an exhaustive search over allocations with the (A9) overlaps gives success probability at most $0.195$ and $0.0026$ (against $e^{-0.3}$, $e^{-1.26}$), and for $k\ge4$ (A11) with Hoeffding (100) gives the bound; the budget is Definition IV.5's $nb=(\lceil Rm\rceil+1)b$, not the proof's smaller $bRm$
--   - generalization: independent uniformly random twists $A_\alpha\in GL_{2k}(\mathbb F_2)$ → every choice of twists; reason: the bound holds for each fixed instance, hence for random ones
--   - encoding: targets $F_\alpha=\phi^{-1}(A_\alpha S_k)\subseteq\mathbb F_{2^{2k}}$ at points $\alpha\in\mathbb F_{2^{2k}}^*$ → the images $A_\alpha S_k\subseteq\mathbb F_2^{2k}$ at points of `Fin m`; reason: XP works in the $\phi$-coordinates; $\phi$ is a bijection and $|\mathbb F_{2^{2k}}^*|=m$
--   - encoding: $\mathbb P(\sum_\alpha X_\alpha\ge t)$ for independent $X_\alpha\sim\mathrm{Ber}(P_\alpha[s_\alpha])$ → `atLeastProb`, the Poisson-binomial weight of success sets of size $\ge t$; reason: the probability under the product of the Bernoulli laws
-- source:
--   Khattar, Shutty, Gidney, Zalcman, Yosri, Maslov, Babbush, Jordan, Verifiable Quantum Advantage via Optimized DQI Circuits, arXiv:2510.10967v2, p. 28, Definition IV.5 and Theorem IV.7 with its proof; Appendix A 1, (A1), (A10)

import Mathlib
import Definitions.hex_c7.hex_f4.Def_OptDQI_XP

namespace OptDQI

/-- Theorem IV.7 (arXiv:2510.10967v2, p. 28; corrected: $k \ge 2$). There is a rate $R$ with
$|R - 1/10| \le 1/100$ such that, with $\mu = \mu_{DQI} = \tfrac12 + \sqrt{\tfrac R2 (1 - \tfrac R2)}$, for every
$k \ge 2$, $m = 2^{2k} - 1$ and $b = 2k$: for every choice of the twists $A_\alpha \in GL_{2k}(\mathbb F_2)$ and
every XP allocation $(s_\alpha)$ with $s_\alpha \le b$ and $\sum_\alpha s_\alpha \le nb$, $n = \lceil Rm\rceil + 1$
the number of coefficients of a polynomial of degree at most $\lceil Rm \rceil$ (Definition IV.5), a single trial
of XP — independent coins of success probabilities $P_\alpha[s_\alpha]$, the best overlap of an affine subspace of
codimension $s_\alpha$ with $A_\alpha S_k$ — satisfies at least $\lfloor \mu m \rfloor$ constraints with probability
at most $\exp(-0.02 m)$. Hence XP needs at least $\exp(0.02 m)$ trials. (At $k = 1$ the printed claim fails.) -/
theorem theorem_IV_7 :
    ∃ R : ℝ, |R - 1 / 10| ≤ 1 / 100 ∧
      ∀ k : ℕ, 2 ≤ k →
        ∀ (L : Fin (tbtM k) → (V k ≃ₗ[ZMod 2] V k)) (s : Fin (tbtM k) → ℕ),
          IsXPAllocation k R s →
          atLeastProb (fun i => xpOverlap k (twistedTarget k (L i)) (s i))
              ⌊muDQI R * (tbtM k : ℝ)⌋₊ ≤
            Real.exp (-(2 / 100 : ℝ) * (tbtM k : ℝ)) := by sorry

end OptDQI
