-- Prove2me | Theorems.hex_e0.hex_68.Thm_WeilConjectures_Etale_oSh_residueField_algebraic
-- name    : WeilConjectures.Etale.oSh_residueField_algebraic
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:30:50.131901+00:00
-- url     : https://prove2.me/theorems/e068785d-b468-51a7-a1c1-5ea6f9e01033
-- title:
--   Residue fields of a strict henselization are algebraic over the base ring
-- statement:
--   For a geometric point $s:\operatorname{Spec}\Omega\to\operatorname{Spec}B$ ($\Omega$ separably closed), $\mathcal O^{sh}$ is the strict henselization of $B$ at $s$. For every prime $x$ of $\mathcal O^{sh}$, every element of the residue field $\kappa(x)$ is a root of a nonzero polynomial with coefficients in the image of $B$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 143.5 (tag 00U4), p. 384. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 33.2 (tag 03PS), p. 45. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Polynomial
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.oSh_residueField_algebraic {B : Type} [CommRing B] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of B)) (x : PrimeSpectrum (OSh s)) (y : x.asIdeal.ResidueField) :
    ∃ q : B[X], q.map ((algebraMap (OSh s) x.asIdeal.ResidueField).comp
        (algebraMap B (OSh s))) ≠ 0 ∧
      (q.map ((algebraMap (OSh s) x.asIdeal.ResidueField).comp
        (algebraMap B (OSh s)))).eval y = 0 := by sorry
