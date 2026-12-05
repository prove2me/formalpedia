-- Prove2me | Theorems.hex_fc.hex_c3.Thm_WeilConjectures_PoincareDuality_TraceFK_qfConst_nativeApp_pullback
-- name    : WeilConjectures.PoincareDuality.TraceFK.qfConst_nativeApp_pullback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:11:31.453864+00:00
-- url     : https://prove2.me/theorems/fcc353fe-e900-5a8f-b378-a483a189e202
-- title:
--   Pulled-back reading of the constant trace of a finite model
-- statement:
--   For a finite model $(j,p)$ — an open immersion $j:U\to P$ followed by a finite morphism $p:P\to Y$ with $j\circ p$ flat and locally of finite presentation — a morphism $v:T\to Y$ and an abelian group $A$, the identity of entry 29 (constant trace = comparison then trace) remains true after applying $v^*$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The quasi-finite trace on constants commutes with base change”, which follows Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Lemma 1.1, p. 135 (PDF p. 151): the trace mapping f_*f^*F → F of a quasi-finite flat morphism, Σ n(β)·s_β on stalks. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
import Mathlib
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.qfConst_nativeApp_pullback
    {U P Y T : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (v : T ⟶ Y) (A : Ab.{1}) :
    (smallEtalePullback v).map ((qfTraceConst (openFiniteModel j p)).app A) =
      (smallEtalePullback v).map
        ((higherDirectImage p 0).map ((shriek j).map (constIso (j ≫ p) A).inv) ≫
          (qfTrace (openFiniteModel j p)).app (const Y A)) := by sorry
