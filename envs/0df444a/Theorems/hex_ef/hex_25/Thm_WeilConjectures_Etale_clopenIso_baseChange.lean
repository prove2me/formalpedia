-- Prove2me | Theorems.hex_ef.hex_25.Thm_WeilConjectures_Etale_clopenIso_baseChange
-- name    : WeilConjectures.Etale.clopenIso_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:38:47.842585+00:00
-- url     : https://prove2.me/theorems/ef259159-0da5-581e-a4b8-5f0ff3cf8298
-- title:
--   $j_!\cong j_*$ for an open and closed immersion commutes with base change
-- statement:
--   For $j$, $j'$ open and closed immersions in a cartesian square $(u,j',j,i)$ and a sheaf $F$, $i^*$ of $j_!F\cong j_*F$ followed by the base change map $i^*j_*\to j'_*u^*$ equals the base change isomorphism of $j_!$ followed by $j'_!u^*F\cong j'_*u^*F$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Remark 21.19.5 (tag 0E47), p. 38. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1
import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.ShriekFin (clopenIso)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.clopenIso_baseChange {U P U' P' : Scheme.{0}} (j : U ⟶ P) (j' : U' ⟶ P')
    [IsOpenImmersion j] [IsClosedImmersion j] [IsOpenImmersion j'] [IsClosedImmersion j']
    {i : P' ⟶ P} {u : U' ⟶ U} (hJ : IsPullback u j' j i) (F : SmallEtaleAbelianSheaf U) :
    (smallEtalePullback i).map ((clopenIso j).hom.app F) ≫ (bcMap hJ).app F =
      (shriekCartesianIso j i u j' hJ).hom.app F ≫
        (clopenIso j').hom.app ((smallEtalePullback u).obj F) := by sorry
