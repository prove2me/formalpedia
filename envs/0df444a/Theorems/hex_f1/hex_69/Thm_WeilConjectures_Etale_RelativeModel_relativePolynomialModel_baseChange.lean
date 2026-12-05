-- Prove2me | Theorems.hex_f1.hex_69.Thm_WeilConjectures_Etale_RelativeModel_relativePolynomialModel_baseChange
-- name    : WeilConjectures.Etale.RelativeModel.relativePolynomialModel_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:01.463577+00:00
-- url     : https://prove2.me/theorems/f169e4bd-31d5-5adf-9b98-f6e647ec36be
-- title:
--   The intermediate model of relative affine space is compatible with base change
-- statement:
--   For a $K$-algebra map $\varphi:A\to A'$ and $d$, the model `relativePolynomialModel K A' d` is related to `relativePolynomialModel K A d` by cartesian squares over $\mathrm{Spec}A'\to\mathrm{Spec}A$, on the open part and on the compactification.
-- source:
--   Stacks Project, chapter Constructions (chapter PDF compiled 2026-07-14), Definition 27.13.2 (tag 01NF), p. 28. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b2.hex_0d.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialModel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open WeilConjectures WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.RelativeModel.relativePolynomialModel_baseChange (K : Type) [Field K]
    {A A' : Type} [CommRing A] [CommRing A'] [Algebra K A] [Algebra K A'] (φ : A →ₐ[K] A')
    (d : ℕ) :
    ∃ i : (relativePolynomialModel K A' d).P ⟶ (relativePolynomialModel K A d).P,
      IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom)))
        (relativePolynomialModel K A' d).j (relativePolynomialModel K A d).j i ∧
      IsPullback i (relativePolynomialModel K A' d).p (relativePolynomialModel K A d).p
        (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by sorry
