-- Prove2me | Theorems.hex_ee.hex_4b.Thm_WeilConjectures_Etale_restrCompIso_assoc
-- name    : WeilConjectures.Etale.restrCompIso_assoc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:55.100104+00:00
-- url     : https://prove2.me/theorems/ee4b2ffb-902e-51f2-aef9-8ae67ab16751
-- title:
--   Associativity of the composition isomorphisms of étale restrictions
-- statement:
--   For composable étale $a$, $b$, $c$ and a sheaf $F$, the two decompositions of $(abc)^*F$ as $a^*b^*c^*F$ by the composition isomorphisms agree, up to transport along associativity.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 3.3.2, p. 195, and 3.3.3, p. 199 (pseudofunctors and their cocycle conditions); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5) and axiom (3.6.5.1), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c3.hex_23.Def_WeilConjectures_Etale_RestrCompIsoAssocDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
universe u

theorem WeilConjectures.Etale.restrCompIso_assoc {U V W Z : Scheme.{u}} (a : U ⟶ V) (b : V ⟶ W) (c : W ⟶ Z) [Etale a] [Etale b]
    [Etale c] (F : SmallEtaleAbelianSheaf Z) :
    (restrCompIso a (b ≫ c)).hom.app F ≫ (restr a).map ((restrCompIso b c).hom.app F) =
      eqToHom (restr_obj_congr (Category.assoc a b c).symm F) ≫ (restrCompIso (a ≫ b) c).hom.app F ≫
        (restrCompIso a b).hom.app ((restr c).obj F) := by sorry
