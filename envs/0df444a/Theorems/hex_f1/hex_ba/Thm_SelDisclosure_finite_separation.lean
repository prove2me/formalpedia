-- Prove2me | Theorems.hex_f1.hex_ba.Thm_SelDisclosure_finite_separation
-- name    : SelDisclosure.finite_separation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:24:44.805432+00:00
-- url     : https://prove2.me/theorems/f1ba6a3e-c57d-5905-8d5c-7ef0eec68fdd
-- title:
--   Separation in truth-leaning equilibria of $\mathcal G_N$: upper pools $\ge v$, lower pools $< v$
-- statement:
--   Let $(\sigma,\beta)$ be a truth-leaning equilibrium of the finite-data game $\mathcal G_N$ ($N\ge1$). Use the following notation:
--
--   - $\pi_c=\max_{m\le c}\mathbb E_{\beta(\cdot\mid m)}[\theta]$ is the outcome of type $c\in\mathcal T_N$;
--   - $q_N(c)$ is the prior of type $c$;
--   - $W(c)=\sum_j w_j(c)\,\theta_j$ is its prior-weighted value, where $w_j(c)$ is the joint probability of the state $\theta_j$ and the type $c$;
--   - for a set of messages $M$, $U(M)=\{c: \exists m\in M,\ m\le c\}$ is the set of types that can send some message of $M$;
--   - $T(v)=\{c:\pi_c\ge v\}$ is the set of types whose outcome is at least $v$.
--
--   Then for every payoff $v\in\mathbb R$ and every set of messages $M$:
--
--   1. (upper pool) the pool $\overline T=T(v)\setminus U(M)$ satisfies
--   $$\sum_{c\in\overline T}W(c)\ \ge\ v\sum_{c\in\overline T}q_N(c);$$
--   2. (lower pool) if the pool $\underline T=U(M)\setminus T(v)$ has positive prior mass, then
--   $$\sum_{c\in\underline T}W(c)\ <\ v\sum_{c\in\underline T}q_N(c).$$
--
--   Equivalently, $\mathbb E[\theta\mid \overline T]\ge v$ whenever $\overline T$ has positive mass, and $\mathbb E[\theta\mid\underline T]<v$.
--
--   This is the separation theorem (Theorem 4, Lemmas 18–19) for truth-leaning equilibria of the finite-data games. Gao notes it "holds as well in truth-leaning equilibria of finite-data games" (Section 6, p. 25), and it is the main tool in the proof of Theorem 14 (Appendix E).
--
--   **Formalization Note.** Pools are finite sets of count vectors, and pooled values are written without division as inequalities between $\sum W$ and $v\sum q_N$. Truth-leaning is `IsTruthLeaning` (a limit of perturbed equilibria).
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Section 6 p. 25 (PDF 26) (separation holds in truth-leaning equilibria of finite-data games) and Appendix E pp. 46-48 (finite Lemma 18); Theorem 4 / Lemmas 18-19 for the continuum; Hart-Kremer-Perry (2017) Prop. 2 and eq. (13)

import Mathlib
import Definitions.hex_9e.hex_6a.Def_SelDisclosure_IsTruthLeaning

namespace SelDisclosure

open Classical in
theorem finite_separation {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D] (G : Game J D) (N : ℕ)
    (hN : 1 ≤ N) (GN : ℕ → ℝ) (hGN : IsDataCountLaw N GN)
    (σ : (D → ℕ) → (D → ℕ) → ℝ) (β : (D → ℕ) → Fin J → ℝ)
    (hTL : IsTruthLeaning G N GN σ β) (v : ℝ) (M : Set (D → ℕ)) :
    v * ∑ c ∈ (countTypes D N).filter
        (fun c => v ≤ finTypeOutcome G N β c ∧ ¬ ∃ m ∈ M, m ≤ c), finPrior G GN c ≤
      ∑ c ∈ (countTypes D N).filter
        (fun c => v ≤ finTypeOutcome G N β c ∧ ¬ ∃ m ∈ M, m ≤ c),
        ∑ j, finWeight G GN c j * G.θ j ∧
    (0 < ∑ c ∈ (countTypes D N).filter
        (fun c => finTypeOutcome G N β c < v ∧ ∃ m ∈ M, m ≤ c), finPrior G GN c →
      ∑ c ∈ (countTypes D N).filter
        (fun c => finTypeOutcome G N β c < v ∧ ∃ m ∈ M, m ≤ c),
        ∑ j, finWeight G GN c j * G.θ j <
      v * ∑ c ∈ (countTypes D N).filter
        (fun c => finTypeOutcome G N β c < v ∧ ∃ m ∈ M, m ≤ c), finPrior G GN c) := by sorry

end SelDisclosure
