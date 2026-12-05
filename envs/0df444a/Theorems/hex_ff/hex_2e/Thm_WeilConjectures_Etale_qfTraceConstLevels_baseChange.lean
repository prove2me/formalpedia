-- Prove2me | Theorems.hex_ff.hex_2e.Thm_WeilConjectures_Etale_qfTraceConstLevels_baseChange
-- name    : WeilConjectures.Etale.qfTraceConstLevels_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T12:12:03.971259+00:00
-- url     : https://prove2.me/theorems/ff2ee7d8-2f04-5f80-a933-8b7eb6eb4502
-- title:
--   (Var 2) for the degree-zero trace on the levels $\Lambda_\nu$
-- statement:
--   Let $u:U\to Y$ and $u':U'\to Y'$ be flat of finite presentation with finite models $a,a'$ related by cartesian squares $a.j\circ v_X=v_P\circ a'.j$ and $a.p\circ v_P=v_Y\circ a'.p$. At each level $\nu$, the pullback along $v_Y$ of the degree-zero trace $\sigma_a:R^0(a)_!\Lambda_{U,\nu}\to\Lambda_{Y,\nu}$, followed by `constIso`, equals the degree-zero base change map `higherShriekBaseChangeLevels` followed by $\sigma_{a'}$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3 (Var 2), pp. 263–264. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
import Mathlib
import Definitions.hex_9e.hex_8a.Def_WeilConjectures_Etale_HigherShriekBaseChangeLevels

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.qfTraceConstLevels_baseChange (ℓ : ℕ) [Fact ℓ.Prime] {U Y U' Y' : Scheme.{0}}
    {u : U ⟶ Y} {u' : U' ⟶ Y'} [Flat u] [LocallyOfFinitePresentation u]
    [Flat u'] [LocallyOfFinitePresentation u']
    (a : Model u) [IsFinite a.p] (a' : Model u') [IsFinite a'.p]
    {vX : U' ⟶ U} {vP : a'.P ⟶ a.P} {vY : Y' ⟶ Y}
    (hJ : IsPullback vX a'.j a.j vP) (hP : IsPullback vP a'.p a.p vY) (ν : ℕ) :
    (smallEtalePullback vY).map
        (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a) :
          CurveTr.Dsh ℓ U ⋙ higher a 0 ⟶ CurveTr.Dsh ℓ Y).app ν) ≫
        (constIso vY ((CurveTr.Lseq ℓ).obj ν)).hom =
      (higherShriekBaseChangeLevels ℓ a.j a.p a'.j a'.p hJ hP 0).app ν ≫
        ((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a') :
          CurveTr.Dsh ℓ U' ⋙ higher a' 0 ⟶ CurveTr.Dsh ℓ Y').app ν := by sorry
