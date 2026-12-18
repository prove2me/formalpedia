-- Prove2me | Theorems.hex_ed.hex_dc.Thm_FrictionAuction_proposition_5_3
-- name    : FrictionAuction.proposition_5_3
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:36:07.16753+00:00
-- url     : https://prove2.me/theorems/eddc581f-c235-53b3-8377-3fe6977b82cc
-- title:
--   Proposition 5.3 — the causes of event (b), and finitely many (b)-updates before the next (a)
-- statement:
--   Run Algorithm 1 with Algorithm 2's directions. Event (b) in Line 4 is caused by one of the following: (i) the right derivatives of the payment functions for some buyers change; (ii) the value of the over-demand function for $X^*$ strictly decreases; (iii) the optimal value of the dual problem (D2) strictly increases; (iv) the unique minimal solution of (D2) strictly increases while the optimal value remains invariant. Precisely, if iteration $t$ ends with event (b) at $p=P_{t+1}$, there is $\varepsilon_0>0$ such that for every $\varepsilon\in(0,\varepsilon_0)$, comparing $p$ with $\tilde p=p-\varepsilon D_t$: some $q'_{ij}(\tilde p_j)\ne q'_{ij}(p_j)$; or $O(X^*;p)<O(X^*;\tilde p)$; or the optimal value of (D2) at $\tilde p$ is strictly smaller than at $p$; or the optimal values agree and the minimal solution of (D2) at $\tilde p$ is $\le$ and $\ne$ the one at $p$. Moreover, event (b) triggers only finitely many updates before the next occurrence of event (a): no infinite execution has, from some iteration on, only iterations ending with event (b).
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
--   - encoding: Algorithm 1: Line 4 increases p along d* until event (a) or (b), with step size c̄(p, d*) → IsIteration: (LSC) of the direction, supp⁺(d) ≠ ∅, step c̄ the least upper bound (IsLUB, a real number) of {λ ≥ 0 : supp⁺(d) is the minimal maximizer of O(·; p + λ'd) for all λ' ∈ [0, λ)}; a run starts at P 0 = 0; reason: c̄ is the first point where event (a) or (b) occurs; IsLUB with a real c̄ makes every step finite, as the algorithm requires, and no sSup junk value can enter
--   - encoding: γ (or ε in Section 7.2) a sufficiently small positive constant with comparisons a₁ + γb₁ > a₂ + γb₂ iff a₁ > a₂ or (a₁ = a₂ and b₁ > b₂) → a + γb is toLex (a, b) in ℝ ×ₗ ℝ (lexicographic order, componentwise addition); dual variables are (ℝ ×ₗ ℝ)-valued; reason: p. 15 defines every comparison involving γ lexicographically and Algorithm 2 represents a + γb by the pair (a, b) (p. 16); this is that model
--   - reading: event (b) is caused by one of (i)–(iv) → for an iteration ending with event (b) at p, for all small ε > 0 one of (i)–(iv) holds between p̃ = p − εd and p; reason: the proof compares p with 'the price vector immediately preceding p', p̃, on which demand is constant (p. 21)
--   - reading: event (b) triggers only a finite number of updates before the next occurrence of event (a) → no infinite sequence (P, D), all of whose prefixes are partial runs with Algorithm 2's directions, has only event-(b) iterations from some t₀ on; reason: the run is deterministic, so 'finitely many consecutive (b)-updates' is the absence of an infinite tail of them
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Proposition 5.3, p. 21

import Mathlib
import Definitions.hex_fb.hex_2f.Def_FrictionAuction_Algorithm1
import Definitions.hex_f0.hex_fa.Def_FrictionAuction_DualD2

namespace FrictionAuction

/-- **Proposition 5.3** (Oki and Sato, arXiv:2604.10563v3, Proposition 5.3, p. 21). Event (b) in
Line 4 of Algorithm 1 is caused by one of the following:
(i) the right derivatives of the payment functions for some buyers change;
(ii) the value of the over-demand function for `X*` strictly decreases;
(iii) the optimal value of the dual problem (D2) strictly increases;
(iv) the unique minimal solution of (D2) strictly increases while the optimal value remains
invariant.
Moreover, event (b) triggers only a finite number of updates before the next occurrence of
event (a).

Here Algorithm 1 uses Algorithm 2's directions. For an iteration `t` ending with event (b) at
`p = P (t+1)`, the cases compare `p` with the prices `p̃ = p − ε D t` just before it, for all
small `ε > 0`. "Moreover": there is no infinite execution in which, from some iteration on,
every iteration ends with event (b).

**Formalization Note.** The proof compares the end price `p` with "the price vector immediately
preceding p", `p̃` (p. 21); this is `p − εD t` for every `ε ∈ (0, ε₀)`. Case (i) is a change of
some `q'_ij` between `p̃_j` and `p_j`; (iii) compares the optimal values of (D2) at `p̃` and `p`;
(iv) compares their minimal solutions (`zt ≤ z`, `zt ≠ z`). An infinite execution is a pair of
sequences `P, D` all of whose prefixes are partial runs with Algorithm 2's directions. -/
theorem proposition_5_3 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M) :
    (∀ (T : ℕ) (P D : ℕ → M → ℝ), IsPartialRun mk T P D →
      (∀ t < T, IsAlg2Output mk (P t) (posSupp (D t)) (D t)) →
      ∀ t < T, ¬ EndsWithEventA mk P D t →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          (∃ (i : N) (j : M),
              rderiv (mk.q i j) ((P (t + 1) - ε • D t) j) ≠ rderiv (mk.q i j) (P (t + 1) j)) ∨
          overDemand mk (posSupp (D t)) (P (t + 1)) <
              overDemand mk (posSupp (D t)) (P (t + 1) - ε • D t) ∨
          (∃ zt z : M → ℝ ×ₗ ℝ, IsD2Minimizer mk (P (t + 1) - ε • D t) zt ∧
              IsD2Minimizer mk (P (t + 1)) z ∧
              d2Obj mk (P (t + 1) - ε • D t) zt < d2Obj mk (P (t + 1)) z) ∨
          (∃ zt z : M → ℝ ×ₗ ℝ, IsD2MinimalSol mk (P (t + 1) - ε • D t) zt ∧
              IsD2MinimalSol mk (P (t + 1)) z ∧
              d2Obj mk (P (t + 1) - ε • D t) zt = d2Obj mk (P (t + 1)) z ∧ zt ≤ z ∧ zt ≠ z)) ∧
    ¬ ∃ (P D : ℕ → M → ℝ) (t₀ : ℕ), (∀ T : ℕ, IsPartialRun mk T P D) ∧
        (∀ t : ℕ, IsAlg2Output mk (P t) (posSupp (D t)) (D t)) ∧
        ∀ t : ℕ, t₀ ≤ t → ¬ EndsWithEventA mk P D t := by sorry

end FrictionAuction
