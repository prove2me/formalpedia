-- Prove2me | Theorems.hex_df.hex_ed.Thm_WeilConjectures_Etale_exists_centered_chain
-- name    : WeilConjectures.Etale.exists_centered_chain
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:38.292159+00:00
-- url     : https://prove2.me/theorems/dfed29ae-c9be-580c-831a-11a17890496d
-- title:
--   A quasi-finite flat chart is joined to a chart centred at a closed point by a chain of translations
-- statement:
--   Let $K$ be algebraically closed, $B$ a finitely generated $K$-algebra, $f:K[x_1,\dots,x_d]\to B$ satisfying `ChartGood`, and $q$ a closed point. There is $f':K[x_1,\dots,x_d]\to B$ satisfying `ChartGood`, centred at $q$ ($f'(x_i)\in q$ for all $i$) and joined to $f$ by a chain of `ChartGood` maps, two consecutive ones differing in at most one coordinate (`ChartChain f f'`).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Lemma 2.6 and its proof, p. 356; Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Theorem 10.34.1 (tag 00FV), p. 68. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_69.hex_5d.Def_WeilConjectures_Etale_ChartGood

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry

theorem WeilConjectures.Etale.exists_centered_chain {K : Type} [Field K] [IsAlgClosed K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] {d : ℕ} (f : MvPolynomial (Fin d) K →ₐ[K] B) (hf : ChartGood f)
    (q : PrimeSpectrum B) (hq : IsClosed ({q} : Set (PrimeSpectrum B))) :
    ∃ f' : MvPolynomial (Fin d) K →ₐ[K] B, ChartChain f f' ∧ ChartGood f' ∧
      ∀ i : Fin d, f' (MvPolynomial.X i) ∈ q.asIdeal := by sorry
