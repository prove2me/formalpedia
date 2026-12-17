-- Prove2me | Theorems.hex_e6.hex_ac.Thm_MeloHernandez2026_prop_not_LCD
-- name    : MeloHernandez2026.prop_not_LCD
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:37:47.260031+00:00
-- url     : https://prove2.me/theorems/e6ac1a4e-f374-57d4-9b17-0631a02852f9
-- title:
--   Proposition 7 (abstract form): if 0 < k_l < t for some l, the code sum_i <a^(k_i) e_i> is not LCD
-- statement:
--   In an involutive inner product algebra, let e_i be pairwise orthogonal self-adjoint idempotents, a in R with a^t = 0 and C = {sum_i y_i a^(k_i) e_i}. If 0 < k_l < t for some l and a^j e_l != 0 for all j < t, then C is not LCD.
-- source:
--   F. D. de Melo-Hernández, C. A. Hernández-Melo and J. A. Dias de Mattos, On orthogonal complement ideals in involutive inner product algebras and applications to LCD group codes, arXiv:2612.26599 (2026), Proposition 7

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

namespace MeloHernandez2026

open MonoidAlgebra

theorem prop_not_LCD {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (s : A → A)
    (B : LinearMap.BilinForm R A) (hB : IsIIPA s B) {ι : Type*} [Fintype ι] (e : ι → A)
    (hidem : ∀ i, e i * e i = e i) (hsa : ∀ i, s (e i) = e i)
    (horth : ∀ i j, i ≠ j → e i * e j = 0) (a : R) (t : ℕ) (ha : a ^ t = 0) (k : ι → ℕ)
    (l : ι) (hk0 : 0 < k l) (hkt : k l < t) (hne : ∀ j < t, a ^ j • e l ≠ 0) :
    ¬ IsDirectSum {x : A | ∃ y : ι → A, x = ∑ i, y i * (a ^ k i • e i)}
      (perp B {x : A | ∃ y : ι → A, x = ∑ i, y i * (a ^ k i • e i)}) := by
  sorry

end MeloHernandez2026
