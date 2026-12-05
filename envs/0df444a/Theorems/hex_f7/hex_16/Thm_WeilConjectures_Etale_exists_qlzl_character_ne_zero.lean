-- Prove2me | Theorems.hex_f7.hex_16.Thm_WeilConjectures_Etale_exists_qlzl_character_ne_zero
-- name    : WeilConjectures.Etale.exists_qlzl_character_ne_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:57:27.657943+00:00
-- url     : https://prove2.me/theorems/f716bc60-f905-5df5-b562-c121af520969
-- title:
--   $\mathbb Q_\ell/\mathbb Z_\ell$ separates $\ell$-power torsion elements
-- statement:
--   Let $A$ be an abelian group and $x\in A$ nonzero with $\ell^Nx=0$. There is a homomorphism $\chi:A\to\mathbb Q_\ell/\mathbb Z_\ell$ with $\chi(x)\neq 0$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 55.1 (tag 01D7): an abelian group is injective if and only if it is divisible, p. 138. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b6.hex_63.Def_WeilConjectures_PoincareDuality_CurveTracePairingComplement

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
universe u v
open WeilConjectures.PoincareDuality
variable (ell : ℕ) [Fact ell.Prime]

theorem WeilConjectures.Etale.exists_qlzl_character_ne_zero
    {A : Type u} [AddCommGroup A] (x : A) (N : ℕ)
    (hx : (ell ^ N) • x = 0) (hne : x ≠ 0) :
    ∃ chi : A →+ QlZl ell, chi x ≠ 0 := by sorry
