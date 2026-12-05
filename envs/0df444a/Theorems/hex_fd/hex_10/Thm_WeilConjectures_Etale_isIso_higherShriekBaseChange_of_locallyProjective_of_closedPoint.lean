-- Prove2me | Theorems.hex_fd.hex_10.Thm_WeilConjectures_Etale_isIso_higherShriekBaseChange_of_locallyProjective_of_closedPoint
-- name    : WeilConjectures.Etale.isIso_higherShriekBaseChange_of_locallyProjective_of_closedPoint
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:17.918737+00:00
-- url     : https://prove2.me/theorems/fd10ebe9-adbe-5541-963d-073ed062e4da
-- title:
--   Base change at a closed point for compactly supported direct images
-- statement:
--   Let $K$, $L$ be perfect, $j:U\to P$ open, $\bar f:P\to S$ quasi-compact, quasi-separated and locally projective over $K$, $g:\operatorname{Spec}L\to S$ a closed immersion with cartesian squares $(g',f')$ and $(u',j')$, and $F$ a sheaf on $U$ killed by some $n>0$. For every $q$, the base change map for $j_!F$ followed by $R^qf'_*$ of $g'^*j_!F\cong j'_!u'^*F$ (`shriekCartesianIso`) is an isomorphism.
--   `higherDirectImageBaseChange h q G` is the base change map $g^*R^qf_*G\to R^qf'_*g'^*G$ for a cartesian square $h$.
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), Chapter I, Theorem 6.1 and remark 6.1′, pp. 61–63; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.2.2–5.2.4, pp. 221–223. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra

theorem WeilConjectures.Etale.isIso_higherShriekBaseChange_of_locallyProjective_of_closedPoint
    (K L : Type) [fieldK : Field K] [perfectK : PerfectField K] [fieldL : Field L]
    [perfectL : PerfectField L]
    {S P P' U U' : Scheme.{0}} (j : U ⟶ P) [openJ : IsOpenImmersion j]
    (fbar : P ⟶ S) [qcF : QuasiCompact fbar] [qsF : QuasiSeparated fbar]
    (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective K fbar)
    (g : Spec (.of L) ⟶ S) [closedG : IsClosedImmersion g]
    {f' : P' ⟶ Spec (.of L)} {g' : P' ⟶ P} (h : IsPullback g' f' fbar g)
    (j' : U' ⟶ P') [openJ' : IsOpenImmersion j'] {u' : U' ⟶ U} (hJ : IsPullback u' j' j g')
    (F : SmallEtaleAbelianSheaf U) {n : ℕ} (hn : 0 < n) (hF : n • 𝟙 F = 0) (q : ℕ) :
    IsIso (higherDirectImageBaseChange h q ((shriek j).obj F) ≫
      (higherDirectImage f' q).map ((shriekCartesianIso j g' u' j' hJ).hom.app F)) := by sorry
