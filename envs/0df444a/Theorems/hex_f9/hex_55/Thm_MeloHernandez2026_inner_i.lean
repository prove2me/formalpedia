-- Prove2me | Theorems.hex_f9.hex_55.Thm_MeloHernandez2026_inner_i
-- name    : MeloHernandez2026.inner_i
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:48:37.992262+00:00
-- url     : https://prove2.me/theorems/f9556ca6-1a99-52eb-a705-5c3c5308e0c2
-- title:
--   Lemma 2: in a commutative involutive inner product algebra, <x, y>_i = <x, y*> is an inner product satisfying (4)
-- statement:
--   If (A, *, <,>) is a commutative involutive inner product algebra, then <x, y>_i = <x, y*> is a symmetric non-degenerate bilinear form satisfying <ab, c>_i = <a, cb>_i = <b, ac>_i.
-- source:
--   F. D. de Melo-Hernández, C. A. Hernández-Melo and J. A. Dias de Mattos, On orthogonal complement ideals in involutive inner product algebras and applications to LCD group codes, arXiv:2612.26599 (2026), Lemma 2

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

namespace MeloHernandez2026

open MonoidAlgebra

theorem inner_i {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (s : A → A)
    (B : LinearMap.BilinForm R A) (hB : IsIIPA s B) :
    ∃ Bi : LinearMap.BilinForm R A, (∀ x y : A, Bi x y = B x (s y)) ∧ IsInnerProductAlgebra Bi := by
  sorry

end MeloHernandez2026
