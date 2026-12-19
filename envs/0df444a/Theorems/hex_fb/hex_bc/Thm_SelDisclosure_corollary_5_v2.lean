-- Prove2me | Theorems.hex_fb.hex_bc.Thm_SelDisclosure_corollary_5_v2
-- name    : SelDisclosure.corollary_5_v2
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:35:04.944117+00:00
-- url     : https://prove2.me/theorems/fbbc23d0-12ba-5553-90aa-166fb24861ab
-- title:
--   Corollary 5 — masquerading, recognized honesty and doubted honesty (corrected: closed middle interval)
-- statement:
--   **Corollary 5.** Under an imitation equilibrium $\sigma^*$ of the main-text game there are, for each state $\theta_j$, real thresholds $z^*_j>z^{**}_j$ such that for $\mu\in(0,1]$:
--   - if $\mu>z^*_j$, the type $\mu f_j$ masquerades as a higher type (with probability one it sends a complete dataset $\mu'f_k$ of a state with $\theta_k>\theta_j$) and receives $\hat u_j(\mu)>\theta_j$;
--   - if $z^{**}_j\le\mu\le z^*_j$, it reports its full dataset and $\hat u_j(\mu)=\theta_j$;
--   - if $\mu<z^{**}_j$, it reports its full dataset and $\hat u_j(\mu)<\theta_j$.
--
--   **Standing assumptions and equilibrium notion.** The game is *regular* (`Regular`): every state has positive prior probability, distinct states have distinct distributions ($f_j\ne f_k$ for $j\ne k$), and the data-mass density is positive on $(0,1)$. An *imitation equilibrium* is a perfect Bayesian equilibrium that satisfies Definition 2.1(a) for every type and Definition 2.1(b) for every type holding a positive mass of data, $\mu\in(0,1]$ (`IsImitationEq_v2`).
--
--   Differences from the source:
--   - correction: μ ∈ (z**_j, z*_j] ⇒ û_j(μ) = θ_j and μ ≤ z**_j ⇒ û_j(μ) < θ_j → z**_j ≤ μ ≤ z*_j ⇒ û_j(μ) = θ_j and μ < z**_j ⇒ û_j(μ) < θ_j; reason: boundary convention: û_j is continuous (Theorem 3), so {μ : û_j(μ) < θ_j} is relatively open in [0,1] and its supremum has û_j = θ_j; the printed form forces that point into the third bullet, a contradiction whenever both {û_j < θ_j} and {û_j ≥ θ_j} meet [0,1] (e.g. j = J with û_J(0) = θ_1 < θ_J = û_J(1)); see DISPROOF.md; excluded cases: none
--   - correction: the remark after the corollary, z*_1 = 0 and z*_J = 1 → not posed; reason: z*_J = 1 follows from the stated bullets (for j = J the first bullet is impossible, so any admissible z*_J ≥ 1 can be lowered to 1); z*_1 = 0 is false with tied states (θ_1 = θ_2: nobody masquerades, so z*_1 ≥ 1) and for J = 1; see DISPROOF.md §5; excluded cases: the z*_1 = 0 remark in every case
--   - reading: 'masquerades as a higher type', 'is honest', 'the receiver believes they are a worse type with positive probability' → σ*(·|μ f_j) is carried by complete datasets of states θ_k > θ_j; σ*(·|μ f_j) is the point mass at μ f_j; û_j(μ) < θ_j; reason: Definition 2.1 and Section 4's description of the three regimes; the belief clause is the payoff inequality it explains
--   - reading: thresholds z*_j > z**_j → real numbers (not necessarily in [0,1]); reason: the corollary does not confine the thresholds to [0,1], and a state whose types all masquerade for μ > 0 (the case the text after the corollary has in mind for j = 1, PDF 19) needs z**_j < z*_j = 0
--   - encoding: the imitation equilibrium σ* (essentially unique, Theorem 3) → every imitation equilibrium `(σ, β)` of the game (`IsImitationEq_v2`); reason: the statement depends only on the outcome, which is the same for all imitation equilibria; quantifying over all of them adds no case
--   - encoding: outcome û_j(μ) = u_σ(μ f_j) for μ f_j ∈ 𝒯 (types as datasets) → `uhat G β j μ` for `μ ∈ [0,1]` and every state index `j`; reason: types are encoded as pairs (μ, j), since distinct states can share a dataset
--   - correction: standing assumptions left implicit in the source (every state has positive prior probability; distinct states have distinct $f_j$, 'any nonzero measure of data fully informs the sender of the state'; $g$ 'supported on $[0,1]$') → the hypothesis `Regular`: $\beta_0(\theta_j)>0$ for all $j$, $f$ injective, $g_j>0$ on $(0,1)$; reason: with a zero-probability state, or a range of data masses of density zero, Bayes' rule leaves the beliefs at the corresponding datasets free and the imitation equilibrium outcome is not unique; with $f_j=f_k$ two states share their datasets and a type cannot 'play a message other than its own dataset' by imitating the other state; excluded cases: priors without full support, $f_j=f_k$ for some $j\ne k$, densities vanishing inside $(0,1)$
--   - correction: Definition 2.1(b) for every type $\mu f_j$, $\mu\in[0,1]$ → for every type with $\mu\in(0,1]$ (`IsImitationEq_v2`), and the outcome $\hat u_j(\mu)$ is asserted for $\mu\in(0,1]$; reason: the type with no data can only send the empty message, so it cannot play a message other than its own dataset; clause (b) at $\mu=0$ forces the posterior mean at the empty message down to $\theta_1$, hence $\hat u_j(0)=\theta_1$ for all $j$, which contradicts continuity of $\hat u_j$ at $0$ whenever types with little data earn more than $\theta_1$; without it, $\hat u_j(0)$ is the posterior mean at the empty message, which is off path and not determined by the equilibrium; excluded cases: $\mu=0$ (a set of types of prior mass zero)
--
--   **Formalization Note.** This statement supersedes `SelDisclosure.corollary_5`, which was disproved as formalized (the counterexample uses a prior that gives a state probability zero, where Bayes' rule leaves beliefs free). The definitions `Regular`, `IsImitationEq_v2` and `frontier_v2` are in `Def_SelDisclosure_IsImitationEq_v2`; all other definitions are unchanged.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Corollary 5, p. 18 (PDF 19)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

/-- **Corollary 5** (Gao, arXiv:2204.07191v3, Corollary 5, p. 18 (PDF 19); boundary corrected).
Under an imitation equilibrium of the main-text game, for each state `θ_j` there are thresholds
`z*_j > z**_j` such that for `μ ∈ [0,1]`:
* if `μ > z*_j`, the type `μ f_j` masquerades as a higher type (with probability one it sends a
  complete dataset `μ' f_k` of a state `θ_k > θ_j`) and `û_j(μ) > θ_j`;
* if `z**_j ≤ μ ≤ z*_j`, it reports its full dataset and `û_j(μ) = θ_j`;
* if `μ < z**_j`, it reports its full dataset and `û_j(μ) < θ_j`.

Correction: the source writes `μ ∈ (z**_j, z*_j]` and `μ ≤ z**_j`; since `û_j` is continuous
(Theorem 3), the set `{μ : û_j(μ) < θ_j}` is relatively open, so the lowest full-information
mass belongs to the middle interval.

**Formalization Note (v2).** The game is assumed regular (`Regular`: positive prior on every
state, pairwise distinct `f_j`, `g_j > 0` on `(0,1)`), the equilibrium notion is
`IsImitationEq_v2` (Definition 2.1(b) only for types with `μ ∈ (0,1]`), and outcomes are asserted
for `μ ∈ (0,1]`: the value `û_j(0)` is the posterior mean at the empty message, which an
equilibrium does not determine. Supersedes `corollary_5`. -/
theorem corollary_5_v2 {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) (hG : MainTextData G)
    (hreg : Regular G) (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq_v2 G σ β) :
    ∀ j : Fin J, ∃ zs zss : ℝ, zss < zs ∧ ∀ μ ∈ Set.Ioc (0 : ℝ) 1,
      (zs < μ →
        σ (μ, j) {m | ∃ μ' ∈ Set.Icc (0 : ℝ) 1, ∃ k : Fin J,
          G.θ j < G.θ k ∧ m = dataset G (μ', k)}ᶜ = 0 ∧ G.θ j < uhat G β j μ) ∧
      (zss ≤ μ → μ ≤ zs →
        σ (μ, j) = Measure.dirac (dataset G (μ, j)) ∧ uhat G β j μ = G.θ j) ∧
      (μ < zss →
        σ (μ, j) = Measure.dirac (dataset G (μ, j)) ∧ uhat G β j μ < G.θ j) := by sorry

end SelDisclosure
