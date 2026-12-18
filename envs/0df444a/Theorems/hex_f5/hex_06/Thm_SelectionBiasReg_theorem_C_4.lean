-- Prove2me | Theorems.hex_f5.hex_06.Thm_SelectionBiasReg_theorem_C_4
-- name    : SelectionBiasReg.theorem_C_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:17.178211+00:00
-- url     : https://prove2.me/theorems/f50697b5-a81e-53b6-b053-58d54216611c
-- title:
--   Theorem C.4 — linear Condition-2 rate with explicit covers while $s^\star$ is not identifiable (corrected: nonempty X, rate codomain, covering-number clause)
-- statement:
--   Let $\mathcal X\subseteq\mathbb R^d$ be bounded and nonempty. There are classes $(F,S,D,Q)$ over $\mathcal X$ such that $\Theta_0=F\times S\times D\times Q$ satisfies Condition 2 with a rate $R(\varepsilon)=\min\{\kappa\varepsilon,1/2\}$, $\kappa>0$, while selectors are not identifiable. Moreover, for every $\zeta>0$, $F$ has a sup-norm $\zeta$-cover inside $F$ of size at most $(1+1/\zeta)^{2d}$. $S$ and $Q$ have two elements each, with covering numbers at most two at every scale, and $D$ is a singleton with covering number $1$ at every scale.
--
--   Differences from the source:
--   - correction: any bounded $\mathcal X\subseteq\mathbb R^d$ → bounded and nonempty $\mathcal X$; reason: for $\mathcal X=\emptyset$ there is no covariate law and selectors are vacuously identifiable, so the claim is false there
--   - correction: Condition 2 with rate $R:\mathbb R_{\ge0}\to(0,1)$ for every $\varepsilon\ge0$ → Condition 2 with $R\ge0$ on $[0,\infty)$ (`Condition2`); reason: the printed condition fails for every nonempty class (take $\theta=\theta'$, $\varepsilon=0$: $0\ge R(0)>0$); the paper's own rates have $R(0)=0$ (Lemma C.6, p. 58) and are unbounded (Theorem 5.14, p. 40)
--   - correction: $S$ and $Q$ have two elements, so their covering numbers are two at every scale → their covering numbers are at most two at every scale ($L^1(\mu)$ for $S$, any $\mu$; TV for $Q$); reason: at any scale at least the distance between the two elements one element covers both, so the covering number is $1$; the proof only uses the upper bound
--   - reading: $R(\varepsilon)=O(\varepsilon)$ → $R(\varepsilon)=\min\{\kappa\varepsilon,1/2\}$ for some $\kappa>0$; reason: the linear rate of Lemma C.6
--   - reading: $F$ admits a $\zeta$-cover of size $(1+1/\zeta)^{O(d)}$ → a cover inside $F$ in sup norm of size at most $(1+1/\zeta)^{2d}$; reason: Lemma C.5 with $BR\le1$ and $1+2/\zeta\le(1+1/\zeta)^2$
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Theorem C.4, p. 57

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification
import Definitions.hex_06.hex_51.Def_SelectionBiasReg_Estimation
import Definitions.hex_48.hex_40.Def_SelectionBiasReg_Regularity
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Theorem C.4 (Estimation of `f⋆` without Identifiability of `s⋆`)** (Kher, Lee, Mehrotra and
Zampetakis, arXiv:2609.38608v1, Theorem C.4, p. 57; corrected: nonempty feature space, covering
numbers of the two-element classes). Let `X ⊆ ℝ^d` be bounded. There exist component classes
`(F, S, D, Q)` over `X` such that `Θ₀ := F × S × D × Q` satisfies Condition 2 with a rate
`R(ε) = O(ε)` and `s⋆ ∈ S` is not identifiable from censored distributions realizable with respect
to `Θ₀`. Moreover the construction can be chosen so that `F` admits a `ζ`-cover of size
`(1 + 1/ζ)^{O(d)}` for every `ζ > 0`, `S` and `Q` have two elements each (so their covering numbers
are at most two at every scale), and `D` is a singleton (so its covering number is 1 at every
scale).

**Formalization Note.**
* `X` is the subtype of a bounded set `Xs ⊆ ℝ^d`, assumed nonempty: for `X = ∅` there is no
  covariate law and selectors are vacuously identifiable, so the claim fails there (excluded case).
* "`R(ε) = O(ε)`" is the linear rate of Lemma C.6: `R(ε) = min{κ ε, 1/2}` for some `κ > 0`.
  Condition 2 is the corrected condition (`R ≥ 0`, see `Condition2`).
* "`(1 + 1/ζ)^{O(d)}`" is pinned to `(1 + 1/ζ)^{2d}` (Lemma C.5 with `BR ≤ 1`, since
  `1 + 2/ζ ≤ (1 + 1/ζ)²`), with the cover inside `F` and in sup norm.
* The printed "their covering numbers are two at every scale" is false at large scales (at any
  scale at least the distance between the two elements, one of them covers both, so the covering
  number is 1); the corrected clause is "at most two", for the distances used in Theorem 4.3
  (`L¹(μ)` for `S`, any `μ`, and total variation for `Q`). `D`'s TV covering number is `1` at every
  scale `γ ≥ 0`. -/
theorem theorem_C_4 {d : ℕ} (Xs : Set (Rd d)) (hb : Bornology.IsBounded Xs) (hne : Xs.Nonempty) :
    ∃ (F : Set (Xs → ℝ)) (S : Set (Xs → ℝ → ℝ)) (D : Set (Measure Xs)) (Q : Set (ℝ → ℝ)),
      ClassesWF F S D Q ∧
      (∃ κ : ℝ, 0 < κ ∧ Condition2 (cartesian F S D Q) (fun ε => min (κ * ε) (1 / 2))) ∧
      ¬ SelectorIdentifiable F S D Q ∧
      (∀ ζ : ℝ, 0 < ζ → ∃ Fζ : Finset (Xs → ℝ), (↑Fζ : Set (Xs → ℝ)) ⊆ F ∧
        (∀ f ∈ F, ∃ g ∈ Fζ, ∀ x : Xs, |f x - g x| ≤ ζ) ∧
        (Fζ.card : ℝ) ≤ (1 + 1 / ζ) ^ (2 * d)) ∧
      S.ncard = 2 ∧ Q.ncard = 2 ∧
      (∀ (μ : Measure (Xs × ℝ)) (γ : ℝ), 0 ≤ γ → coverNum (l1DistSel μ) γ S ≤ 2) ∧
      (∀ γ : ℝ, 0 ≤ γ → coverNum tvDistQ γ Q ≤ 2) ∧
      D.ncard = 1 ∧ (∀ γ : ℝ, 0 ≤ γ → coverNum tvDistE γ D = 1) := by sorry

end SelectionBiasReg
