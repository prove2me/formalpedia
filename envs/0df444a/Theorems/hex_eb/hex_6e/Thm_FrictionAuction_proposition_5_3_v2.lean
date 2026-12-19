-- Prove2me | Theorems.hex_eb.hex_6e.Thm_FrictionAuction_proposition_5_3_v2
-- name    : FrictionAuction.proposition_5_3_v2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T21:01:10.099047+00:00
-- url     : https://prove2.me/theorems/eb6e55a4-5123-59a2-9627-6cdb91d36efc
-- title:
--   Proposition 5.3 — event (b) between two events (a) (corrected: separable case, Assumption 4.1, as in Observation 5.4: every iteration ends with event (a))
-- statement:
--   Assume the payment functions are separable (Assumption 4.1): $q'_{ij}(p_j)=\alpha_i\beta_j$ for all $i$, $j$ and $p_j\ge0$, with $\alpha\in\mathbb R^N_{++}$, $\beta\in\mathbb R^M_{++}$. Run Algorithm 1 with the direction of Proposition 4.2 ($d^*_j=1/\beta_j$ for $j\in X^*$ and $d^*_j=0$ otherwise). Then no iteration ends with event (b): at the end of every iteration the set $X^*$ identified in Line 2 has ceased to be the minimal maximizer of $O(\cdot;p)$ (event (a)). In particular event (b) triggers no update between two occurrences of event (a). This is Observation 5.4 of the source; Case (i) cannot occur because the slopes are constant.
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
--   - encoding: Algorithm 1: Line 4 increases p along d* until event (a) or (b), with step size c̄(p, d*) → IsIteration: (LSC) of the direction, supp⁺(d) ≠ ∅, step c̄ the least upper bound (IsLUB, a real number) of {λ ≥ 0 : supp⁺(d) is the minimal maximizer of O(·; p + λ'd) for all λ' ∈ [0, λ)}; a run starts at P 0 = 0; reason: c̄ is the first point where event (a) or (b) occurs; IsLUB with a real c̄ makes every step finite, as the algorithm requires, and no sSup junk value can enter
--   reading: event (b) in Line 4 is triggered only by Case (i) (Observation 5.4, p. 22) → every iteration of every partial run with the direction of Proposition 4.2 ends with event (a); reason: under Assumption 4.1 as stated ($q'_{ij}(p_j)=\alpha_i\beta_j$ for all $p_j$) the right derivatives never change, so Case (i) is empty
--   correction: classification of event (b) into Cases (i)–(iv) and its finiteness, for all payment functions with Algorithm 2's directions → the separable case (Assumption 4.1) with the direction of Proposition 4.2, where the statement is Observation 5.4; reason: both parts fail in the stated generality. For two unit-supply goods and five unit-demand buyers with linear payments, slopes $(\tfrac1{100},\tfrac1{100})$, $(\tfrac1{100},\tfrac1{100})$, $(1,1)$, $(\tfrac1{20},\tfrac1{10})$, $(1,4)$ and singleton values $(\tfrac1{100},0)$, $(0,\tfrac1{100})$, $(1,1)$, $(\tfrac1{20},\tfrac1{10})$, $(1,4)$, $X^*=\{1,2\}$ is the minimal maximizer while $1\le(1-p_1)/(1-p_2)\le4$ and Algorithm 2 returns $(1,10)$ at ratio $1$ and $(20,\tfrac14)$ at ratio $4$. At the price where the ratio reaches $4$ the slopes, the over-demand of $X^*$, the optimal value of (D2) and its minimal solution are the same as immediately before, so none of (i)–(iv) holds; and the run then consists of infinitely many consecutive iterations ending with event (b). The proof of Case (iv) (p. 21) takes the minimal solution of (D2) to be constant during an iteration. Excluded: non-separable payment functions
--
--   **Formalization Note.** This statement supersedes `FrictionAuction.proposition_5_3`, which was stated for all payment functions with Algorithm 2's directions and was disproved. It has not been proved.
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Proposition 5.3, p. 21

import Mathlib
import Definitions.hex_fb.hex_2f.Def_FrictionAuction_Algorithm1
import Definitions.hex_f0.hex_fa.Def_FrictionAuction_DualD2

namespace FrictionAuction

/-- **Proposition 5.3** (Oki and Sato, arXiv:2604.10563v3, Proposition 5.3, p. 21), corrected to
the separable case, where it is Observation 5.4 (p. 22): "Under Assumption 4.1, event (b) in
Line 4 is triggered only by Case (i)."

Under Assumption 4.1 (`q'_ij(p_j) = α_i β_j` for all `p_j ≥ 0`, so no right derivative ever
changes and Case (i) cannot occur), run Algorithm 1 with the direction of Proposition 4.2
(`d*_j = 1/β_j` on `X*`, `0` elsewhere). Then no iteration ends with event (b): every iteration
ends with event (a). In particular event (b) triggers no update at all between two occurrences
of event (a).

**Correction.** The source states the classification (i)–(iv) and the finiteness of event (b)
for all payment functions, with the directions of Algorithm 2. Both fail in that generality on
the instance described in `FrictionAuction.theorem_3_1_v2`: at the price where the ratio
`(1 − p₁)/(1 − p₂)` reaches `4`, the slopes, the over-demand of `X*`, the optimal value of (D2)
and its minimal solution are the same as just before, and the run then has infinitely many
consecutive iterations ending with event (b).

**Formalization Note.** Iteration `t` ends with event (a) when `supp⁺(D t)` is no longer the
minimal maximizer of `O(·; P (t+1))` (`EndsWithEventA`); otherwise it ends with event (b). -/
theorem proposition_5_3_v2 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (α : N → ℝ) (β : M → ℝ) (hA : Assumption41 mk α β) :
    ∀ (T : ℕ) (P D : ℕ → M → ℝ), IsPartialRun mk T P D →
      (∀ t < T, ∃ Xs : Finset M, IsMinMaxOverDemanded mk (P t) Xs ∧
        D t = fun j => if j ∈ Xs then 1 / β j else 0) →
      ∀ t < T, EndsWithEventA mk P D t := by sorry

end FrictionAuction
