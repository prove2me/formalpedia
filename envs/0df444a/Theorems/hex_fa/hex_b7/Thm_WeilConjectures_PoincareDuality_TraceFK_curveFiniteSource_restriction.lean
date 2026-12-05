-- Prove2me | Theorems.hex_fa.hex_b7.Thm_WeilConjectures_PoincareDuality_TraceFK_curveFiniteSource_restriction
-- name    : WeilConjectures.PoincareDuality.TraceFK.curveFiniteSource_restriction
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:09:22.040797+00:00
-- url     : https://prove2.me/theorems/fab7da69-c3d5-5960-ba96-bc578d679c48
-- title:
--   Restriction of the source class of the finite trace along a cartesian square
-- statement:
--   Consider two finite models $(j,p)$ and $(j',p')$, with $j:U\to P$, $p:P\to Y$, $j':U'\to P'$, $p':P'\to Y'$ ($j,j'$ open immersions, $p,p'$ finite, $j\circ p$ and $j'\circ p'$ flat and locally of finite presentation), related by cartesian squares $U'=U\times_PP'$ (maps $u,j'$) and $P'=P\times_YY'$ (maps $i,p'$) over $v:Y'\to Y$, and an abelian group $B$. For $z\in H^2(P,j_!B_U)$, restricting $z$ along $Y'\to Y$ through the base change map and $H^2(Y,p_*-)\cong H^2(P,-)$, then applying $e:i^*j_!B_U\cong j'_!B_{U'}$, equals restricting along $i:P'\to P$ and applying $e$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The chart trace on a fibre class is the curve trace of the restricted class”, which follows E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

theorem WeilConjectures.PoincareDuality.TraceFK.curveFiniteSource_restriction
    {U P Y U' P' Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
    [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
    {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
    (B : Ab.{1}) (z : ((shriek j).obj (const U B)).H 2) :
    let C := (shriek j).obj (const U B)
    let C' := (shriek j').obj (const U' B)
    let e : (smallEtalePullback i).obj C ⟶ C' :=
      (shriekCartesianIso j i u j' hJ).hom.app (const U B) ≫
        (shriek j').map (constIso u B).hom
    Sheaf.H.map ((smallEtalePushforward p').map e) 2
      (pullbackCoeff v
        ((smallEtalePullbackPushforwardAdjunction v).homEquiv _ _ ((bcMap hP).app C))
        2 ((HFiniteEquiv p C 2).symm z)) =
      (HFiniteEquiv p' C' 2).symm
        (Sheaf.H.map e 2
          (pullbackCoeff i ((smallEtalePullbackPushforwardAdjunction i).unit.app C) 2 z)) := by sorry
