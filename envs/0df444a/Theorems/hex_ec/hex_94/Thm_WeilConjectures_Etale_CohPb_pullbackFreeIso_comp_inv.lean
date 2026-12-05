-- Prove2me | Theorems.hex_ec.hex_94.Thm_WeilConjectures_Etale_CohPb_pullbackFreeIso_comp_inv
-- name    : WeilConjectures.Etale.CohPb.pullbackFreeIso_comp_inv
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:13:30.126994+00:00
-- url     : https://prove2.me/theorems/ec94dc20-81d1-5678-88b8-23d875319dd8
-- title:
--   The identification of pulled-back free sheaves is compatible with composition
-- statement:
--   For morphisms of schemes $A\xrightarrow{a}B\xrightarrow{b}C$ and an étale $C$-scheme $W$, the inverse of the isomorphism $(b\circ a)^{*}\mathbb Z[W]\cong\mathbb Z[W\times_CA]$, followed by the isomorphism $(b\circ a)^{*}\cong a^{*}b^{*}$, equals the composite of the map induced on free sheaves by the base change isomorphism `bcComp`, the inverse of $a^{*}\mathbb Z[W\times_CB]\cong\mathbb Z[W\times_CA]$, and $a^{*}$ applied to the inverse of $b^{*}\mathbb Z[W]\cong\mathbb Z[W\times_CB]$.
-- source:
--   Auxiliary result of this formalization (bookkeeping of canonical isomorphisms), no specific source.  Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8d.hex_a6.Def_WeilConjectures_Etale_CohPullback

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.CohPb
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {A B C : Scheme.{u}}

theorem WeilConjectures.Etale.CohPb.pullbackFreeIso_comp_inv (a : A ⟶ B) (b : B ⟶ C) (W : C.Etale) :
    (pullbackFreeIso (a ≫ b) W).inv ≫ (smallEtalePullbackComp a b).hom.app _ =
      (freeSheafFunctor _).map ((bcComp a b).hom.app W) ≫ (pullbackFreeIso a _).inv ≫
        (smallEtalePullback a).map (pullbackFreeIso b W).inv := by sorry
