-- Prove2me | Theorems.hex_f7.hex_a6.Thm_FrictionAuction_proposition_3_8
-- name    : FrictionAuction.proposition_3_8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:34:26.436347+00:00
-- url     : https://prove2.me/theorems/f7a635fd-f467-5f84-ba67-6b1ffcee477a
-- title:
--   Proposition 3.8 — decomposition of demand and rank functions at p + εd
-- statement:
--   Let $p\in\mathbb R^M_+$, $d\in\mathbb R^M_+$, $X=\operatorname{supp}^+(d)$, and $\tilde\rho_i=(\check\rho_i(\cdot;p))^{M\setminus X}$. There is $\delta>0$ such that for every $\varepsilon\in(0,\delta)$:
--   (i) $D_i(p+\varepsilon d)\subseteq\{x_i\in D_i(p):x_i(X)=\mu_i(X;p)\}$ for each $i$;
--   (ii) for $X_1\subseteq X$ and $X_2\subseteq M\setminus X$: $\check\rho(X_1\cup X_2;p+\varepsilon d)=\check\rho(X_1;p+\varepsilon d)+\check\rho(X_2;p)$ and $\hat\rho(X_1\cup X_2;p+\varepsilon d)=\check\rho(X_1;p+\varepsilon d)+\hat\rho(X_2;p)$;
--   (iii) for each $i$, $\check D_i(p+\varepsilon d)=\check D_i(p)|_{M\setminus X}\oplus\arg\min_{y_i\in B(\tilde\rho_i)}\sum_{j\in X}q'_{ij}(p_j)d_jy_{ij}$, where $\check D_i(p)|_{M\setminus X}=B(\check\rho_i(\cdot;p)|_{M\setminus X})$.
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
--   - reading: for any ε ∈ (0, δ), with δ fixed implicitly so that Lemma 3.7 holds (p. 11) → ∃ δ > 0, ∀ ε ∈ (0, δ); reason: the paper fixes δ once and for all; its choice in the proof of Lemma 3.7 (eq. (26), p. 35) also keeps every slope of q_ij constant along the segment, which the conclusion needs
--   - encoding: Ď_i(p)|_{M∖X} ⊕ argmin_{y ∈ B(ρ̃_i)} … → the set of x : M → ℤ whose restriction to M ∖ X lies in B(ρ̌_i(·; p)|_{M∖X}) and whose restriction to X lies in the argmin over B(ρ̃_i) (vectors on the subtype X); reason: the paper recalls Ď_i(p)|_{M∖X} = B(ρ̌_i(·; p)|_{M∖X}) (p. 11); a direct sum of sets on the disjoint coordinate sets M ∖ X and X is this product
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Proposition 3.8, p. 11

import Mathlib
import Definitions.hex_f0.hex_fa.Def_FrictionAuction_DualD2

namespace FrictionAuction

/-- **Proposition 3.8** (Oki and Sato, arXiv:2604.10563v3, Proposition 3.8, p. 11). Let
`p ∈ ℝ^M_+`, `d ∈ ℝ^M_+`, `X = supp⁺(d)`, and `ρ̃_i = (ρ̌_i(·; p))^{M∖X}`. There is `δ > 0` such
that for every `ε ∈ (0, δ)`:
(i) `D_i(p + εd) ⊆ {x ∈ D_i(p) : x(X) = µ_i(X; p)}` for each `i`;
(ii) for `X₁ ⊆ X` and `X₂ ⊆ M ∖ X`:
`ρ̌(X₁ ∪ X₂; p + εd) = ρ̌(X₁; p + εd) + ρ̌(X₂; p)` and
`ρ̂(X₁ ∪ X₂; p + εd) = ρ̌(X₁; p + εd) + ρ̂(X₂; p)`;
(iii) for each `i`, `Ď_i(p + εd) = Ď_i(p)|_{M∖X} ⊕ argmin_{y ∈ B(ρ̃_i)} ∑_{j ∈ X} q'_ij(p_j) d_j y_j`.

**Formalization Note.** "For any ε ∈ (0, δ)" with "δ fixed such that Lemma 3.7 holds" (p. 11) is
stated as `∃ δ > 0, ∀ ε ∈ (0, δ)`; the proof of Lemma 3.7 (eq. (26), p. 35) includes in `δ` the
first point where a slope of some `q_ij` changes along `d`. `Ď_i(p)|_{M∖X}` is, as the paper
recalls, `B(ρ̌_i(·; p)|_{M∖X})`; the direct sum is the set of `x` whose restriction to `M ∖ X`
lies in it and whose restriction to `X` lies in the argmin. -/
theorem proposition_3_8 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p d : M → ℝ) (hp : ∀ j, 0 ≤ p j) (hd : ∀ j, 0 ≤ d j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      (∀ i : N, demand mk i (p + ε • d) ⊆
        {x | x ∈ demand mk i p ∧ setSum x (posSupp d) = req mk i (posSupp d) p}) ∧
      (∀ X₁ X₂ : Finset M, X₁ ⊆ posSupp d → X₂ ⊆ Finset.univ \ posSupp d →
        rankMinTot mk (X₁ ∪ X₂) (p + ε • d) =
            rankMinTot mk X₁ (p + ε • d) + rankMinTot mk X₂ p ∧
          rankMaxTot mk (X₁ ∪ X₂) (p + ε • d) =
            rankMinTot mk X₁ (p + ε • d) + rankMaxTot mk X₂ p) ∧
      (∀ i : N, minDemand mk i (p + ε • d) =
        {x | restrictVec x (Finset.univ \ posSupp d) ∈
              basePoly (restrictRank (fun Y => rankMin mk i Y p) (Finset.univ \ posSupp d)) ∧
            restrictVec x (posSupp d) ∈
              {y | y ∈ basePoly (contractedRank mk i p (posSupp d)) ∧
                ∀ y' ∈ basePoly (contractedRank mk i p (posSupp d)),
                  ∑ j : posSupp d, rderiv (mk.q i j) (p j) * d j * (y j : ℝ) ≤
                    ∑ j : posSupp d, rderiv (mk.q i j) (p j) * d j * (y' j : ℝ)}}) := by sorry

end FrictionAuction
