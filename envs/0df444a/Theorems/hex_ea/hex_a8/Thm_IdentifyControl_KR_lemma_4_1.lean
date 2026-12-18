-- Prove2me | Theorems.hex_ea.hex_a8.Thm_IdentifyControl_KR_lemma_4_1
-- name    : IdentifyControl.KR.lemma_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:26:09.526911+00:00
-- url     : https://prove2.me/theorems/eaa83c5a-21d9-5bbf-a588-ded441af88a2
-- title:
--   Khot–Regev Lemma 4.1 ($k=2$): $t$-labels from monotone families of $p$-biased measure $\ge\delta/2$
-- statement:
--   This is Lemma 4.1 of Khot and Regev for $k=2$, stated for the two label families attached to a single constraint.
--
--   Let $0<\varepsilon<\frac12$, $\delta>0$ and $p=\frac12-\varepsilon$. There is a number $t=t(\varepsilon,\delta)$ with the following property. For every $N$ there is a rule $\mathcal F\mapsto L[\mathcal F]$ assigning to each family $\mathcal F$ of subsets of $[N]$ a set of labels $L[\mathcal F]\subseteq[N]$, such that
--
--   1. if $\mathcal F$ is monotone (closed under supersets) and $\mu_p(\mathcal F)\ge\delta/2$, then $|L[\mathcal F]|\le t$;
--   2. if $\mathcal F_1,\mathcal F_2$ are monotone with $\mu_p(\mathcal F_1),\mu_p(\mathcal F_2)\ge\delta/2$, and $\pi$ is a permutation of $[N]$ such that $\pi(G)\cap F\ne\emptyset$ for all $G\in\mathcal F_1$, $F\in\mathcal F_2$, then $\pi(a)\in L[\mathcal F_2]$ for some $a\in L[\mathcal F_1]$.
--
--   Here $\mu_p(\mathcal F)=\sum_{F\in\mathcal F}p^{|F|}(1-p)^{N-|F|}$. In the source, $L[x]$ is built from the family $\mathcal F[x]$ of one block of an independent set: Friedgut's junta theorem gives a small core, and the labels of non-negligible influence are added. The lemma then gives a $t$-labeling satisfying every constraint between the heavy variables $X^*$ (those with $\mu_p(\mathcal F[x])\ge\delta/2$). This contradicts the NO case of the Strong Unique Games Conjecture and proves the soundness of the reduction to vertex cover.
--
--   **Formalization Note** In the source $t$ also depends on $k$, here fixed to $2$. The constraint between $x_1$ and $x_2$ is the permutation $\pi$. The cross-intersection hypothesis is what independence of the set gives for the blocks of $x_1$ and $x_2$ (for $k=2$ the edges join $(x_1,G)$ and $(x_2,F)$ whenever $\pi(G)\cap F=\emptyset$). The non-emptiness of $L[x]$ asserted in the source is not needed and is omitted.
-- source:
--   Khot, Regev, Vertex cover might be hard to approximate to within 2-epsilon, J. Comput. Syst. Sci. 74(3) (2008) 335-349; https://cs.nyu.edu/~khot/papers/vc_hard.pdf, Section 4.3, Lemma 4.1 (p. 13), proved in Section 4.4 (pp. 14-16), case k = 2

import Mathlib
import Definitions.hex_e8.hex_e9.Def_IdentifyControl_StrongUGC

set_option autoImplicit false

namespace IdentifyControl.KR

theorem lemma_4_1 (ε δ : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) (hδ : 0 < δ) :
    ∃ t : ℕ, ∀ N : ℕ, ∃ Lsel : Finset (Finset (Fin N)) → Finset (Fin N),
      (∀ 𝓕 : Finset (Finset (Fin N)), (∀ F ∈ 𝓕, ∀ G, F ⊆ G → G ∈ 𝓕) →
        δ / 2 ≤ muP (1 / 2 - ε) 𝓕 → (Lsel 𝓕).card ≤ t) ∧
      ∀ 𝓕₁ 𝓕₂ : Finset (Finset (Fin N)), (∀ F ∈ 𝓕₁, ∀ G, F ⊆ G → G ∈ 𝓕₁) →
        (∀ F ∈ 𝓕₂, ∀ G, F ⊆ G → G ∈ 𝓕₂) →
        δ / 2 ≤ muP (1 / 2 - ε) 𝓕₁ → δ / 2 ≤ muP (1 / 2 - ε) 𝓕₂ →
        ∀ π : Equiv.Perm (Fin N), (∀ G ∈ 𝓕₁, ∀ F ∈ 𝓕₂, ∃ a ∈ G, π a ∈ F) →
          ∃ a ∈ Lsel 𝓕₁, π a ∈ Lsel 𝓕₂ := by sorry

end IdentifyControl.KR
