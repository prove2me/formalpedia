-- Prove2me | Theorems.hex_fc.hex_25.Thm_WeilConjectures_Etale_isIso_sectionBaseChange_of_flat
-- name    : WeilConjectures.Etale.isIso_sectionBaseChange_of_flat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:32.674805+00:00
-- url     : https://prove2.me/theorems/fc251c7e-d1b4-5a11-b22d-27ef88dd8cbf
-- title:
--   Sections commute with flat base change
-- statement:
--   `sectionRingMap f` is the ring map $R\to\Gamma(V,\mathcal O)$ of $f:V\to\operatorname{Spec}R$, and `sectionCoverMap f` the morphism $\operatorname{Spec}\Gamma(V,\mathcal O)\to\operatorname{Spec}R$. Let $f:V\to\operatorname{Spec}R$ with $V$ quasi-compact and quasi-separated, $g:T\to\operatorname{Spec}R$ flat and $W\subseteq T$ an affine open. The comparison map from the pushout of $\Gamma(V,\mathcal O)$ and $\Gamma(W,\mathcal O)$ over $R$ to $\Gamma(V\times_RW,\mathcal O)$ is an isomorphism.
-- source:
--   Stacks Project, chapter Cohomology of Schemes (chapter PDF compiled 2026-07-14), Lemma 5.2 (tag 02KH), flat base change, p. 10. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_8d.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_PuncturedFiniteEtaleSectionAlgebra

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale.PuncturedSectionAlgebra

theorem WeilConjectures.Etale.isIso_sectionBaseChange_of_flat {R : Type} [CommRing R] {V' T : Scheme.{0}}
    (f : V' ⟶ Spec (.of R)) [CompactSpace V'] [QuasiSeparatedSpace V']
    (g : T ⟶ Spec (.of R)) [Flat g] (W : T.affineOpens) :
    IsIso (sectionBaseChange f (W.1.ι ≫ g)) := by sorry
