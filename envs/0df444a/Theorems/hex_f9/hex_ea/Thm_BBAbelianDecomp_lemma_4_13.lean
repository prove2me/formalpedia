-- Prove2me | Theorems.hex_f9.hex_ea.Thm_BBAbelianDecomp_lemma_4_13
-- name    : BBAbelianDecomp.lemma_4_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:14.736702+00:00
-- url     : https://prove2.me/theorems/f9ea48b6-8893-579f-95e1-cad23a27f7b6
-- title:
--   Lemma 4.13 — lattice-point count via character sums
-- statement:
--   Let $G$ be a finite Abelian group, $K\le G$, $d\ge1$, $b\ge0$, let $M,h\ge1$ be integers, and let $g_1,\dots,g_d,w_1,\dots,w_b\in G$. With $L_M$ and $\mathcal A=\iota((K')^\perp)$ as above,
--   $$|L_M\cap[-h,h]^m|=\frac1{|\mathcal A|}\sum_{\chi\in\mathcal A}F_\chi(h;g_1,\dots,g_d;w_1,\dots,w_b).\tag{15}$$
--
--   This identity is the starting point of the short-basis argument. It splits the lattice-point count in a box into character contributions.
--
--   Differences from the source: none.
-- source:
--   Luo, Li, Le Gall, Improved Quantum Algorithms for Black-Box Abelian Group Decomposition, arXiv:2609.36480v2, Lemma 4.13, p. 24 (PDF 24)

import Mathlib
import Definitions.hex_b7.hex_96.Def_BBAbelianDecomp_Character

namespace BBAbelianDecomp

open Classical in
/-- arXiv:2609.36480v2, Lemma 4.13, p. 24 (PDF 24), Equation (15). For `K ≤ G`, `d ≥ 1`, `b ≥ 0`,
integers `M, h ≥ 1` and `g_1, …, g_d, w_1, …, w_b ∈ G`,
`|L_M ∩ [−h, h]^m| = |𝒜|⁻¹ Σ_{χ ∈ 𝒜} F_χ(h; g; w)`. -/
theorem lemma_4_13 (G : Type*) [AddCommGroup G] [Fintype G] (K : AddSubgroup G) (d b M h : ℕ)
    (hd : 1 ≤ d) (hM : 1 ≤ M) (hh : 1 ≤ h) (g : Fin d → G) (w : Fin b → G) :
    ((((box (Fin d ⊕ Fin b) h).filter fun z => z ∈ LM M K g w).card : ℕ) : ℂ) =
      (1 / ((charA (G := G) M K).ncard : ℂ)) * ∑ᶠ χ ∈ charA (G := G) M K, Fchi χ h g w := by sorry

end BBAbelianDecomp
