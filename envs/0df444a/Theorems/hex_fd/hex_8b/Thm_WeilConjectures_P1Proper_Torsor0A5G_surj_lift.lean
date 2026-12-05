-- Prove2me | Theorems.hex_fd.hex_8b.Thm_WeilConjectures_P1Proper_Torsor0A5G_surj_lift
-- name    : WeilConjectures.P1Proper.Torsor0A5G.surj_lift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:51:55.39321+00:00
-- url     : https://prove2.me/theorems/fd8b5f35-03c3-5aa0-969d-5a70e16a0bb4
-- title:
--   The lifted torsor is surjective
-- statement:
--   The finite étale torsor over $X$ lifting a torsor on the closed fibre (Stacks 0A5G) has surjective structure map.
-- source:
--   Stacks Project, Tag 0A5G; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f9.hex_aa.Def_WeilConjectures_P1Proper_ClosedFibreFiniteCovers
import Definitions.hex_6b.hex_40.Def_WeilConjectures_P1Proper_ClosedFibreFiniteCoversComplement
import Definitions.hex_40.hex_42.Def_WeilConjectures_P1Proper_Torsor0A5GBasic

open WeilConjectures WeilConjectures.P1Proper
open WeilConjectures.P1Proper.Torsor0A5G
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open FFaith
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u v
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [HenselianLocalRing A]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A)) [IsProper f]
  {M : Type v} [AddCommGroup M]
  {E : Scheme.{u}} (p : E ⟶ X) [IsFinite p] [AlgebraicGeometry.Etale p]
  (Q : FEtTorsor (fibre f) M) (e : pullback p (fibreι f) ≅ Q.E)
  (he : e.hom ≫ Q.p = fibreMap f p)
include he

theorem WeilConjectures.P1Proper.Torsor0A5G.surj_lift : Function.Surjective p.base := by sorry
