-- Prove2me | Theorems.hex_f3.hex_9d.Thm_FullHolant_Supplement_lemma_F_6_19_four_two_block
-- name    : FullHolant.Supplement.lemma_F_6_19_four_two_block
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:24:14.757186+00:00
-- url     : https://prove2.me/theorems/f39d9c91-05ea-46b8-bff7-c0215131bd41
-- title:
--   Theorem F.6.19 (proof) — closing the binary block of a $(4+2)$ support cancels at most two phases
-- statement:
--   This is the $(4+2)$-support case in the proof of Theorem F.6.19 (Arity-six factorization from contractions).
--
--   On a $(4+2)$ partition-coset support, the four nonzero coefficients are written $c_{uv}$ in block variables. Closing the binary block with phase $s$ gives, after normalizing its orientation, the quaternary contraction
--   $$(c_{00}-s\,c_{01})\,\delta_{0000}+(c_{10}-s\,c_{11})\,\delta_{1111}.$$
--   Let $c_{01},c_{11}\ne0$ and let $\Phi$ be a finite set of phases.
--   1. At most two phases $s\in\Phi$ make one of the two coefficients $c_{00}-sc_{01}$, $c_{10}-sc_{11}$ vanish.
--   2. Consequently, if $|\Phi|\ge3$, some phase $s\in\Phi$ makes both coefficients nonzero. That contraction then has exactly two nonzero entries.
--
--   Since $N\ge3$ phases are available, this produces a nonzero contraction with a two-point support. A member of $\mathcal B_N([4])$ has four support points, so the $(4+2)$ support is excluded.
--
--   **Formalization Note.** The phases form an arbitrary finite set $\Phi\subseteq\mathbb C$. Only the nonvanishing of $c_{01}$ and $c_{11}$ is needed for the count.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.19, second paragraph ('On a (4+2) support ... Closing the binary block gives, after normalizing its orientation, (c00 - s c01) delta_0000 + (c10 - s c11) delta_1111. At most two phases are forbidden by cancellation. Since N >= 3, some contraction again has exactly two nonzero entries.'), p.F-43 (PDF p.61).

import Mathlib

set_option autoImplicit false

open Finset

namespace FullHolant.Supplement

theorem lemma_F_6_19_four_two_block (c₀₀ c₀₁ c₁₀ c₁₁ : ℂ) (h₀₁ : c₀₁ ≠ 0) (h₁₁ : c₁₁ ≠ 0) (Φ : Finset ℂ) :
    (Φ.filter (fun s => c₀₀ - s * c₀₁ = 0 ∨ c₁₀ - s * c₁₁ = 0)).card ≤ 2 ∧
    (3 ≤ Φ.card → ∃ s ∈ Φ, c₀₀ - s * c₀₁ ≠ 0 ∧ c₁₀ - s * c₁₁ ≠ 0) := by sorry

end FullHolant.Supplement
