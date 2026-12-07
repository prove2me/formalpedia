-- Prove2me | Theorems.hex_e0.hex_fb.Thm_WeilConjectures_Etale_pullPlusShriekComp_id_left
-- name    : WeilConjectures.Etale.pullPlusShriekComp_id_left
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:27:13.563172+00:00
-- url     : https://prove2.me/theorems/e0fb4170-d166-5b21-ab27-dcf9ab0f5c33
-- title:
--   Unit axiom for the composition of extensions by zero on $D^+$
-- statement:
--   For an open immersion $u$ and $K\in D^+$, the transport along $1\circ u=u$ followed by $(1u)_!^+\cong u_!^+1_!^+$ is $u_!^+$ of the inverse of $1_!^+\cong\mathrm{id}$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), condition 1) (normalization), p. 111; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3a.hex_7d.Def_WeilConjectures_Etale_PullPlusShriekCompIdLeftDefs

attribute [local instance] WeilConjectures.Etale.sq1dShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)

open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp

theorem WeilConjectures.Etale.pullPlusShriekComp_id_left {X T : Scheme.{0}} (u : X ⟶ T) [IsOpenImmersion u]
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    eqToHom (by simp only [Category.id_comp] :
        (pullPlus (shriek u)).obj K = (pullPlus (shriek (𝟙 X ≫ u))).obj K) ≫
        (pPSC (𝟙 X) u).hom.app K =
      (pullPlus (shriek u)).map ((shriekIdPlus X).inv.app K) := by sorry
