-- Prove2me | Theorems.hex_f8.hex_f0.Thm_OptCorrEqEFG_proposition_6
-- name    : OptCorrEqEFG.proposition_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:45:10.739333+00:00
-- url     : https://prove2.me/theorems/f8f0a62f-a164-5cad-a718-4d1c74cce624
-- title:
--   Proposition 6 — Carathéodory compression of correlation plans on a set of history tuples
-- statement:
--   Let $G$ be an extensive-form game with perfect recall and $\mu\in\Delta(\Sigma)$ a correlation plan. For every finite set $H$ of history tuples there exist a set $S\subseteq\Sigma$ and a correlation plan $\mu'$ with $S=\mathrm{supp}(\mu')$, $|S|\le|H|+1$, and $\sum_{\boldsymbol\sigma}\mu(\boldsymbol\sigma)\mathbb 1_{\boldsymbol\sigma}[\boldsymbol h]=\sum_{\boldsymbol\sigma}\mu'(\boldsymbol\sigma)\mathbb 1_{\boldsymbol\sigma}[\boldsymbol h]$ for all $\boldsymbol h\in H$.
--
--   Differences from the source:
--   - encoding: sets of histories H ⊆ ℋ (|H| its cardinality) → finite sets of tuples of lists of pairs of numbers; reason: |H| + 1 bounds a finite support only for finite H; a pair that is not an information set and action of the player is consistent with no strategy
--   - encoding: players 1..n, abstract information sets and action sets → players Fin n, information sets and actions numbered 0, 1, …, the tree on a finite node type with labelled parent edges; reason: Lean convention; every finite game has such a description and renaming changes no instance
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Proposition 6, p. 33

import Mathlib
import Definitions.hex_00.hex_c6.Def_OptCorrEqEFG_Game

set_option autoImplicit false

namespace OptCorrEqEFG

open EFG

/-- **Proposition 6** (Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Proposition 6, p. 33). Let `μ ∈ Δ(Σ)` be a correlation plan. For all
sets of histories `H ⊆ ℋ`, there exist a set `S ⊆ Σ` of pure strategy profiles and a correlation
plan `μ' ∈ Δ(Σ)` such that `S = supp(μ')`, `|S| ≤ |H| + 1` and for all `𝒉 ∈ H`,
`Σ_{𝝈 ∈ Σ} μ(𝝈) 𝟙_𝝈[𝒉] = Σ_{𝝈 ∈ Σ} μ'(𝝈) 𝟙_𝝈[𝒉]`.

**Formalization Note.** `H` is a finite set of history tuples (`|H|` is its cardinality); a
history tuple is any `n`-tuple of lists of pairs `(I, a)` (a pair that is not an information set
and action of the player is consistent with no strategy). `supp(μ') = {𝝈 | μ'(𝝈) ≠ 0}`. The game is
well-formed with perfect recall (standing assumption). -/
theorem proposition_6 {V : Type} [Fintype V] [DecidableEq V] (G : EFG V) (hG : G.WellFormed)
    (hPR : G.PerfectRecall) (μ : G.Prof → ℝ) (hμ : G.IsPlan μ) (H : Finset G.HTuple) :
    ∃ (S : Finset G.Prof) (μ' : G.Prof → ℝ), G.IsPlan μ' ∧
      S = Finset.univ.filter (fun σ => μ' σ ≠ 0) ∧ S.card ≤ H.card + 1 ∧
      ∀ h ∈ H, ∑ σ, μ σ * EFG.ind (G.ProfConsH σ h) = ∑ σ, μ' σ * EFG.ind (G.ProfConsH σ h) := by sorry

end OptCorrEqEFG
