-- Prove2me | Theorems.hex_ff.hex_36.Thm_HamSimOptLB_lemma_4
-- name    : HamSimOptLB.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:42:34.009741+00:00
-- url     : https://prove2.me/theorems/ff36c0d8-267f-5057-958f-bf7c3f523185
-- title:
--   Lemma 4 — a unit-time gate (query) lower bound $\Omega(\min_K(K+\lambda_K^2/\epsilon))$ implies $\Omega(\min_K(Kt+t^2\lambda_K^2/\epsilon))$ for the time-dependent instances
-- statement:
--   Let the coefficients satisfy $\pi/2\ge a_1\ge\dots\ge a_L>0$. Read $\Omega(\cdot)$ additively: "cost $+\,C\ge c\cdot\min(\dots)$" with absolute constants $c>0$, $C\ge0$, for every $\epsilon\in(0,\epsilon_0)$, $\epsilon_0>0$ absolute.
--
--   **(Gate.)** Suppose there are $c,C,\epsilon_0$ such that for every $L$, $\vec a$, $\epsilon\in(0,\epsilon_0)$ and every channel $\mathcal E$ using $G$ two-qubit gates on the $2L$ qubits of Definition B.1 with $\tfrac12\|\mathcal U_{H_{2q}(\vec a)}(\rho)-\mathcal E(\rho)\|_1\le\epsilon$ for all density matrices $\rho$ (unit-time evolution), $G+C\ge c\min_{0\le K\le L}(K+\lambda_K^2/\epsilon)$ (B5). Then there are $c',C',\epsilon_0'$ such that for every positive integer $t$, every $L$, $\vec a$, $\epsilon\in(0,\epsilon_0')$ and every channel $\mathcal E$ using $G$ two-qubit gates on the $2Lt$ qubits of Definition B.3 that $\epsilon$-approximates (on every input) the evolution over $(0,t]$ under $H_{2q}(\vec a,\tau)$, $G+C'\ge c'\min_{0\le K\le L}(Kt+t^2\lambda_K^2/\epsilon)$ (B6).
--
--   **(Query.)** Suppose there are $c,C,\epsilon_0$ such that for every $L$, $\vec a$, $\epsilon\in(0,\epsilon_0)$ there is a probability distribution $\mu$ on $\{\pm1\}^L$ such that every randomized adaptive algorithm with classical access to the sign oracle $O_s(j)=s_j$ making at most $Q$ queries whose output channel $\mathcal E_s$ satisfies $\sum_s\mu(s)\tfrac12\|\mathcal U_s(\rho)-\mathcal E_s(\rho)\|_1\le\epsilon$ for all $\rho$ ($U_s=e^{-iH_{1q}(\vec a,s)}$, Definition B.2) has $Q+C\ge c\min_K(K+\lambda_K^2/\epsilon)$. Then there are $c',C',\epsilon_0'$ such that for every positive integer $t$, $L$, $\vec a$, $\epsilon\in(0,\epsilon_0')$ there is a probability distribution on $s=(s^{(1)},\dots,s^{(t)})\in(\{\pm1\}^L)^t$ such that every such algorithm with access to the block-indexed oracle $O_s(b,j)=s^{(b)}_j$ that $\epsilon$-approximates on average the evolution over $(0,t]$ under $H_{1q}(\vec a,s,\tau)$ (Definition B.4) has $Q+C'\ge c'\min_K(Kt+t^2\lambda_K^2/\epsilon)$.
--
--   Differences from the source:
--   - reading: Ω(min_K(K + λ_K²/ϵ)) (B5) implies Ω(min_K(Kt + t²λ_K²/ϵ)) (B6), for sufficiently small ϵ → additive form cost + C ≥ c·min with absolute c > 0, C ≥ 0, ϵ₀ > 0 on both sides (∃ c C ϵ₀ quantified before t, L, a, ϵ); reason: on the Definition B.1/B.2 domain (coefficients not normalised) min_K(K + λ_K²/ϵ) can be far below 1 and the multiplicative unit-time bound is false (small coefficients let the identity channel succeed), so a multiplicative hypothesis would make the implication vacuous; the additive form is what Lemmas 6-9 supply, and the proof (B10)-(B15) gives c' = c/4, C' = C
--   - reading: a query lower bound 'for the time-independent Hamiltonian in Definition B.2' (resp. B.4) → for every L, a, ϵ there exists a probability distribution μ on the signs (on ({±1}^L)^t for B.4) such that every algorithm meeting the average error ϵ under μ satisfies the bound; reason: the query lower bound is distributional, as in Theorem 2 ('There is a distribution over Hamiltonians') and Lemmas 8-9 (the distribution P of (D2))
--   - reading: 'must make Q queries … for Q satisfying' / 'making Q classical queries' → Q bounds the number of queries on every run (MakesAtMost Q); reason: Definition B.5: 'After at most Q oracle calls'; the bound is on the query depth, not an expectation
--   - generalization: π/2 ≥ a_1 ≥ … ≥ a_L > 0 (implicitly L ≥ 1) → IsHardCoeff a for every L : ℕ, L = 0 included; reason: at L = 0 the Hamiltonian is 0, λ = 0, K* = 0 and the bound is trivially true; for L ≥ 1 it is the printed statement
--   - encoding: π/2 ≥ a_1 ≥ a_2 ≥ … ≥ a_L > 0 → IsHardCoeff a: Antitone a, ∀ i, 0 < a i, ∀ i, a i ≤ π/2; reason: for an antitone vector a_1 ≤ π/2 is equivalent to every a_i ≤ π/2
--   - encoding: 1-based coefficients a_1, …, a_L and λ_K = Σ_{j>K} a_j → a : Fin L → ℝ (0-based, a_j = a ⟨j−1, _⟩), tailMass a K = Σ over 0-based i ≥ K; reason: Lean convention; same values
--   - encoding: min over 0 ≤ K ≤ L → splitCost: Finset.inf' over the nonempty Finset.range (L + 1); reason: the minimum of finitely many reals; K = 0 and K = L included
--   - encoding: ½‖X − Y‖₁ for all density matrices ρ of the system → SparseHamSim.traceDist (½ · sum of singular values) for all ρ with IsDensity ρ (PSD, trace 1); reason: Lean convention; same quantity
--   - encoding: E_H = Σ_r p_r E_{H,r}, each E_{H,r}(ρ) = tr_{A_r}(W_r(ρ ⊗ |0⟩⟨0|_{A_r})W_r†) with at most G two-qubit gates and any number of one-qubit gates (C1) → IsGateChannel G E: a finite convex combination of dilationChannel W_r, gates unitaries on 1 or 2 qubits, twoQubitCount W_r ≤ G; reason: the paper's mixture is a finite sum Σ_r p_r; any mixture over a larger index set is approximated by finite ones within any δ > 0, and the bound is continuous in ϵ, so no instance is lost
--   - encoding: an algorithm with classical oracle access, randomized and adaptive, outputting a channel after at most Q calls (Definition B.5) → QueryAlgorithm: a finitely supported distribution over decision trees with Kraus-channel leaves; MakesAtMost Q bounds every root-to-leaf path; output = Σ_r p_r (leaf channel reached); reason: the paper's internal randomness is a finite mixture as in Appendix C; infinite mixtures are approximated by finite ones within any δ and the bound is continuous in ϵ; every CPTP map has a finite Kraus form
--   - encoding: 2Lt qubits in t blocks of pairs (A^{(b)}_j, B^{(b)}_j); H(τ) = H^{(⌈τ⌉)} on τ ∈ (0, t]; U_H by T exp → labels (Fin t × Fin L) × Fin 2 (0-based block b, pair j, side A = 0 / B = 1); U2qTD t a = ordered product of e^{−iH2qBlock a b} over b (U1qTD for B.4); reason: for a piecewise-constant Hamiltonian the time-ordered exponential is this ordered product (Eq. (B8))
--   - encoding: signs s ∈ {±1}^L (Definition B.2), s = (s^{(1)}, …, s^{(t)}) (Definition B.4), oracle O_H, equivalently the sign oracles O_s(j) = s_j and O_s(b, j) = s^{(b)}_j (Definition B.5) → s : Fin L → ℤˣ (resp. Fin t → Fin L → ℤˣ), queries Fin L (resp. Fin t × Fin L) answered by signOracle s (resp. blockSignOracle s) with answers in ℤˣ; L qubits labelled Fin L (Lt qubits labelled Fin t × Fin L); reason: Definition B.5 states that for these instances O_H is equivalent to the sign oracle and counts each call to O_s as one query; Lean convention, same instances
-- source:
--   A. Zlokapa, R. R. Allen, A. W. Harrow, Optimal Lower Bounds for Hamiltonian Simulation, arXiv:2607.19852v1, Lemma 4, p. 9

import Mathlib
import Definitions.hex_32.hex_58.Def_SparseHamSim_TraceDist
import Definitions.hex_9f.hex_b0.Def_HamSimOptLB_GateModel
import Definitions.hex_21.hex_d7.Def_HamSimOptLB_QueryModel
import Definitions.hex_22.hex_4b.Def_HamSimOptLB_GateInstances
import Definitions.hex_23.hex_c8.Def_HamSimOptLB_QueryInstances

namespace HamSimOptLB

open SparseHamSim

/-- **Lemma 4** (Time-dependent to time-independent reduction; arXiv:2607.19852v1, Lemma 4, p. 9).
Both halves, with `Ω(·)` read additively (`cost + C ≥ c · min`, absolute `c > 0`, `C ≥ 0`, for every
`ϵ` below an absolute `ϵ₀`) and coefficients `π/2 ≥ a_1 ≥ ⋯ ≥ a_L > 0`.

* (gate) A gate lower bound `G + C ≥ c · min_{0≤K≤L}(K + λ_K²/ϵ)` (B5) for every channel using `G`
  two-qubit gates that `ϵ`-approximates (in trace distance, on every input) the unit-time evolution
  under `H_2q(a)` (Definition B.1) implies a gate lower bound
  `G + C' ≥ c' · min_{0≤K≤L}(Kt + t²λ_K²/ϵ)` (B6) for every positive integer `t` and every channel
  that `ϵ`-approximates the evolution over `(0, t]` under `H_2q(a, τ)` (Definition B.3).
* (query) A query lower bound — for every `L`, `a`, `ϵ` a distribution `μ` on the signs such that
  every algorithm with classical access to `O_s(j) = s_j` making at most `Q` queries and satisfying
  `∑_s μ(s) · ½‖U_s(ρ) − E_s(ρ)‖₁ ≤ ϵ` for all `ρ` has `Q + C ≥ c · min_K(K + λ_K²/ϵ)`, for the
  instances `H_1q(a, s)` of Definition B.2 — implies the query lower bound
  `Q + C' ≥ c' · min_K(Kt + t²λ_K²/ϵ)` for the instances `H_1q(a, s, τ)` of Definition B.4 with the
  block-indexed oracle `O_s(b, j) = s^{(b)}_j` and a distribution on `s = (s^{(1)}, …, s^{(t)})`. -/
theorem lemma_4 :
    ((∃ c > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ ϵ₀ > (0 : ℝ),
        ∀ (L : ℕ) (a : Fin L → ℝ), IsHardCoeff a → ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀ →
        ∀ (G : ℕ) (E : Op (Fin L × Fin 2) → Op (Fin L × Fin 2)), IsGateChannel G E →
        (∀ ρ, IsDensity ρ → traceDist (conjBy (U2q a) ρ) (E ρ) ≤ ϵ) →
        c * splitCost a 1 ϵ ≤ (G : ℝ) + C) →
      (∃ c' > (0 : ℝ), ∃ C' ≥ (0 : ℝ), ∃ ϵ₀' > (0 : ℝ),
        ∀ t : ℕ, 1 ≤ t → ∀ (L : ℕ) (a : Fin L → ℝ), IsHardCoeff a → ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀' →
        ∀ (G : ℕ) (E : Op ((Fin t × Fin L) × Fin 2) → Op ((Fin t × Fin L) × Fin 2)),
        IsGateChannel G E →
        (∀ ρ, IsDensity ρ → traceDist (conjBy (U2qTD t a) ρ) (E ρ) ≤ ϵ) →
        c' * splitCost a (t : ℝ) ϵ ≤ (G : ℝ) + C')) ∧
    ((∃ c > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ ϵ₀ > (0 : ℝ),
        ∀ (L : ℕ) (a : Fin L → ℝ), IsHardCoeff a → ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀ →
        ∃ μ : (Fin L → ℤˣ) → ℝ, (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1 ∧
        ∀ (Q : ℕ) (alg : QueryAlgorithm (Fin L) ℤˣ (Fin L)), alg.MakesAtMost Q →
        (∀ ρ, IsDensity ρ →
          ∑ s, μ s * traceDist (conjBy (U1q a s) ρ) (alg.output (signOracle s) ρ) ≤ ϵ) →
        c * splitCost a 1 ϵ ≤ (Q : ℝ) + C) →
      (∃ c' > (0 : ℝ), ∃ C' ≥ (0 : ℝ), ∃ ϵ₀' > (0 : ℝ),
        ∀ t : ℕ, 1 ≤ t → ∀ (L : ℕ) (a : Fin L → ℝ), IsHardCoeff a → ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀' →
        ∃ μ : (Fin t → Fin L → ℤˣ) → ℝ, (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1 ∧
        ∀ (Q : ℕ) (alg : QueryAlgorithm (Fin t × Fin L) ℤˣ (Fin t × Fin L)), alg.MakesAtMost Q →
        (∀ ρ, IsDensity ρ →
          ∑ s, μ s * traceDist (conjBy (U1qTD t a s) ρ) (alg.output (blockSignOracle s) ρ) ≤ ϵ) →
        c' * splitCost a (t : ℝ) ϵ ≤ (Q : ℝ) + C')) := by sorry

end HamSimOptLB
