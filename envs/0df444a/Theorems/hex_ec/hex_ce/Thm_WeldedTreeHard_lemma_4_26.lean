-- Prove2me | Theorems.hex_ec.hex_ce.Thm_WeldedTreeHard_lemma_4_26
-- name    : WeldedTreeHard.lemma_4_26
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:38.469537+00:00
-- url     : https://prove2.me/theorems/ecce84aa-e009-5361-8ddb-0d9df53a555c
-- title:
--   Lemma 4.26 — error orthogonality: ⟨Vζ_b − ζ′_b | Vζ_c − ζ′_c⟩ = 0 for different groups b ≠ c
-- statement:
--   Standing assumptions of Section 4.3 (p. 30): $n\ge16$ even, a welded tree with a proper coloring, a weld record $\rho$, a direction $\sigma$, $T=8q+1$ ($q\ge1$) and Eq. (61) $2^{14}(T+1)^4/\sqrt N<1$.
--   For every compression primitive $V$, algorithm basis state $a$, $j\in[0,T]$, two different assignment groups $b\ne c$ in $B_{V,a,j}$ and all coefficients: $\langle V\zeta_b-\zeta'_b\,|\,V\zeta_c-\zeta'_c\rangle=0$ (101).
--
--   Differences from the source:
--   - encoding: two different groups b, c (sets of descriptions) → two different group data (type and base, and the queried location for type (ii), the source for type (iv)); reason: a group is determined by its type and base (p. 42)
--   - reading: C^out "forms a valid instance which can be created using c̃pWT" (p. 32) → the logical graph of C^out ∪ {ρ} is a forest (in ValidDesc); reason: the only property the proofs use (proof of Lemma 4.17, p. 33, via Lemma 4.7); "can be created" is not otherwise defined
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
--   - encoding: color sequences τβ, maps ϕ : H → V_n ∪ {⊥}, locations of 𝒫 = (([0,M]∖{r})×{o}) ∪ (H×{i}) → lists with τβ = τ ++ [β]; ϕ as a map ↥H → Option (Fin |V_n|) used through a total function (⊥ off H); locations Sum.inl u / Sum.inr τ; P as its set of pairs; reason: a change of representation; same objects
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Lemma 4.26 (Error orthogonality), p. 42

import Mathlib
import Definitions.hex_a8.hex_42.Def_WeldedTreeHard_Escape

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Lemma 4.26** (Error orthogonality; Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 4.26, p. 42). Fix a
primitive `V` and two different groups `b, c ∈ B_{V,a,j}`. Then `⟨V ζ_b − ζ'_b | V ζ_c − ζ'_c⟩ = 0` (101).

**Formalization Note.** For any coefficients of the two groups; groups of any type; `j ∈ [0, T]`.
Standing assumptions of Section 4.3 (p. 30): `n ≥ 16` even, any valid welded tree (`l = n/2`), a fixed weld record `ρ` and direction `σ`, `T = 8q + 1` for a number of queries `q ≥ 1`, and Eq. (61) `2^{14}(T + 1)^4/√N < 1`. -/
theorem lemma_4_26 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G) (σ : Bool) (q : ℕ) (hq : 1 ≤ q)
    (h61 : (2 : ℝ) ^ 14 * ((numSteps q : ℝ) + 1) ^ 4 / Real.sqrt (2 ^ n) < 1) (W : Type) [Fintype W] [DecidableEq W] (a : QReg n × W) (V : Prim) (j : ℕ) (hj : j ≤ (numSteps q))
    (g g' : AGroup (n / 2) G) (hg : IsGroup (n / 2) G ρ σ (numSteps q) V a j g)
    (hg' : IsGroup (n / 2) G ρ σ (numSteps q) V a j g') (hne : g ≠ g') (c₀ c₀' : ℂ) (c c' : AVal → ℂ) :
    inner ℂ (primOpA (n / 2) G W V (zeta (n / 2) G ρ σ a g c₀ c) - zetaP (n / 2) G ρ σ a g c₀ c)
      (primOpA (n / 2) G W V (zeta (n / 2) G ρ σ a g' c₀' c') - zetaP (n / 2) G ρ σ a g' c₀' c') =
      0 := by sorry

end WeldedTreeHard
