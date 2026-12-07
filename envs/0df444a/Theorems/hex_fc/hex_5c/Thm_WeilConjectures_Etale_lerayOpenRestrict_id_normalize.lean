-- Prove2me | Theorems.hex_fc.hex_5c.Thm_WeilConjectures_Etale_lerayOpenRestrict_id_normalize
-- name    : WeilConjectures.Etale.lerayOpenRestrict_id_normalize
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:27:10.858317+00:00
-- url     : https://prove2.me/theorems/fc5ca720-9011-57aa-beb8-e7f5295317f6
-- title:
--   Normalization of the inner comparison through the derived open restriction
-- statement:
--   For a dominating model $(u,a)$ of $j$ and $M\in D^+$, $j^*$ of the transport $1\circ u=u$, the derived open restriction and $1_!\cong\mathrm{id}$ compose to the derived open base change isomorphism at $u_!M$, followed by $R1_*\cong\mathrm{id}$ and the inverse unit of $u_!\dashv u^*$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.5–5.1.6, pp. 215–216; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), condition 1) (normalization), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_00.Def_WeilConjectures_Etale_LerayOpenRestrictIdNormalizeDefs

attribute [local instance] WeilConjectures.Etale.sq1eShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)

open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb derivedPushOpenBaseChangeNatIso openShriekUnitNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
open private WeilConjectures.PoincareDuality.TraceFK.shriekPushId from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
local notation "lOR" => WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict
local notation "sPI" => WeilConjectures.PoincareDuality.TraceFK.shriekPushId

theorem WeilConjectures.Etale.lerayOpenRestrict_id_normalize {X P T : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (a : T ⟶ P) (u : X ⟶ T) [IsOpenImmersion u] (H : IsPullback u (𝟙 X) a j)
    (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (pullPlus (restr j)).map (eqToHom (by simp only [Category.id_comp] :
        (lerayShriekAb u a).obj M = (lerayShriekAb ((𝟙 X) ≫ u) a).obj M)) ≫
        (lOR u (𝟙 X) a j H (𝟙 X)).hom.app M ≫ (sPI X).hom.app M =
      (derivedPushOpenBaseChangeNatIso u (𝟙 X) a j H).hom.app ((pullPlus (shriek u)).obj M) ≫
        (pushIdPlus X).hom.app ((pullPlus (restr u)).obj ((pullPlus (shriek u)).obj M)) ≫
        (openShriekUnitNatIso u).inv.app M := by sorry
