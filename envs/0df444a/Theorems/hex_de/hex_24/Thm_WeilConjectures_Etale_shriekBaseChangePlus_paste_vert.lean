-- Prove2me | Theorems.hex_de.hex_24.Thm_WeilConjectures_Etale_shriekBaseChangePlus_paste_vert
-- name    : WeilConjectures.Etale.shriekBaseChangePlus_paste_vert
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:23.999149+00:00
-- url     : https://prove2.me/theorems/de24b727-954d-5a64-8b39-784e4556c21b
-- title:
--   The base change isomorphism of $j_!$ is transitive for vertical pasting
-- statement:
--   For cartesian squares $h_j:(v_U,j',j,v_P)$ and $h_P:(v_P,j_P',j_P,v_X)$ over open immersions and $K\in D^+(U)$, the base change isomorphism of $(j_Pj)_!$ for the pasted square is $v_X^*$ of $(j_Pj)_!\cong j_{P!}j_!$, followed by the base change of $j_{P!}$ at $j_!K$, $j'_{P!}$ of the base change of $j_!$, and $j'_{P!}j'_!\cong(j'_Pj')_!$.
--   `shriekBaseChangePlus h` is the base change isomorphism $v_P^*j_!\cong j'_!v_U^*$ on $D^+$ for a cartesian square $h$ over an open immersion $j$, and `restrBaseChangePlus h` the restriction isomorphism $j'^*v_P^*\cong v_U^*j^*$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Remark 21.19.5 (tag 0E47), p. 38. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fb.hex_62.Def_WeilConjectures_Etale_ShriekBaseChangePlusPasteVertDefs

attribute [local instance] WeilConjectures.Etale.o3bc5fgSolShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Homological

open WeilConjectures.TraceFormula.Additivity (pullPlus)
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
variable {U P X U' P' X' : Scheme.{0}} {j : U ⟶ P} [IsOpenImmersion j] {jP : P ⟶ X}
  [IsOpenImmersion jP] {j' : U' ⟶ P'} [IsOpenImmersion j'] {jP' : P' ⟶ X'} [IsOpenImmersion jP']
  {vU : U' ⟶ U} {vP : P' ⟶ P} {vX : X' ⟶ X}
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.shriekBaseChangePlus_paste_vert (hj : IsPullback vU j' j vP) (hP : IsPullback vP jP' jP vX)
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) :
    (shriekBaseChangePlus (hj.paste_vert hP)).hom.app K =
      (pullPlus (smallEtalePullback vX)).map
          ((WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp j jP).hom.app K) ≫
        (shriekBaseChangePlus hP).hom.app ((pullPlus (shriek j)).obj K) ≫
        (pullPlus (shriek jP')).map ((shriekBaseChangePlus hj).hom.app K) ≫
        (WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp j' jP').inv.app
          ((pullPlus (smallEtalePullback vU)).obj K) := by sorry
