-- Prove2me | Theorems.hex_f0.hex_9c.Thm_LeeYangGap_SpectralGap_asano_diagonal
-- name    : LeeYangGap.SpectralGap.asano_diagonal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:11:01.522377+00:00
-- url     : https://prove2.me/theorems/f09c12d8-8fdd-4547-913b-f76a65853060
-- title:
--   Asano contraction of all variable pairs
-- statement:
--   Let $c:\{0,1\}^n\times\{0,1\}^n\to\mathbb C$ and consider the multiaffine polynomial in $2n$ variables
--   $$P(u,v)=\sum_{a,b\in\{0,1\}^n} c(a,b)\,u^a v^b,\qquad u^a=\prod_i u_i^{a_i}.$$
--   If $P(u,v)\neq0$ whenever $|u_i|<1$ and $|v_i|<1$ for all $i$, then the contracted polynomial
--   $$\sum_{a\in\{0,1\}^n} c(a,a)\,y^a$$
--   has no zero with $|y_i|<1$ for all $i$.
--
--   This is the Asano contraction lemma applied to the $n$ pairs $(u_i,v_i)$ simultaneously; it is the basic closure property of Lee–Yang tensors used to prove the zero-freeness of the Trotterized partition function (Lemma 2 of the source).
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Lemma 2 (via Asano contraction; Wong-Bravyi-Gosset-Liu, Lemma 1 / Lemma 14)

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem asano_diagonal {n : ℕ} (c : Config n → Config n → ℂ)
    (hc : ∀ u v : Fin n → ℂ, (∀ i, ‖u i‖ < 1) → (∀ i, ‖v i‖ < 1) →
      ∑ a : Config n, ∑ b : Config n, c a b * (∏ i, u i ^ (a i).val) * ∏ i, v i ^ (b i).val ≠ 0)
    (y : Fin n → ℂ) (hy : ∀ i, ‖y i‖ < 1) :
    ∑ a : Config n, c a a * ∏ i, y i ^ (a i).val ≠ 0 := by sorry
end LeeYangGap.SpectralGap
