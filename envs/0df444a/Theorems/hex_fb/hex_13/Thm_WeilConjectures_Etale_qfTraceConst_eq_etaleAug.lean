-- Prove2me | Theorems.hex_fb.hex_13.Thm_WeilConjectures_Etale_qfTraceConst_eq_etaleAug
-- name    : WeilConjectures.Etale.qfTraceConst_eq_etaleAug
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T12:14:06.67468+00:00
-- url     : https://prove2.me/theorems/fb133e16-1441-5905-9c0c-93da126b361a
-- title:
--   For an étale map with finite model, the degree-zero trace is the adjunction counit
-- statement:
--   Let $g:U\to W$ be étale with a finite model $m$ ($m.p\,m.j$ étale) and $A$ an abelian group. Through $g_!\cong(m.p)_*m.j_!\cong R^0(m)_!$, the degree-zero trace $\sigma_m$ on $A_U$ is the counit $g_!g^*A_W\to A_W$ (`etaleAug g A`).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.11, p. 268; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.1.2–6.1.4, pp. 259–261. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_3b.hex_a4.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy1
import Definitions.hex_20.hex_29.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy3
import Definitions.hex_1c.hex_c7.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy4
import Definitions.hex_55.hex_2e.Def_WeilConjectures_Etale_TraceFlatShriekFiniteGeneratorHeavy
import Definitions.hex_00.hex_0c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy5
import Definitions.hex_f2.hex_d3.Def_WeilConjectures_Etale_TraceFlatShriekFiniteSupportHeavy
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
import Mathlib

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.qfTraceConst_eq_etaleAug {U W : Scheme.{0}} (g : U ⟶ W) [Etale g] (m : Model g) [IsFinite m.p]
    [Etale (m.j ≫ m.p)] (A : Ab.{1}) :
    (WeilConjectures.TraceFormula.Additivity.shriekEqIso m.fac).inv.app (const U A) ≫
        (shriekCompFiniteIso m.j m.p).hom.app (const U A) ≫
        (higherDirectImageZeroIso m.p).inv.app ((shriek m.j).obj (const U A)) ≫
        (qfTraceConst m).app A =
      etaleAug g A := by sorry
