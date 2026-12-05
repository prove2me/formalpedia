-- Prove2me | Theorems.hex_e9.hex_59.Thm_WeilConjectures_PoincareDuality_TraceFK_qfTrace_openFiniteModel_baseChange
-- name    : WeilConjectures.PoincareDuality.TraceFK.qfTrace_openFiniteModel_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:38:44.810063+00:00
-- url     : https://prove2.me/theorems/e959253a-b426-5af9-8bcb-e70b1ed4fc33
-- title:
--   The quasi-finite trace commutes with base change
-- statement:
--   For finite models in a cartesian situation, the trace on constant sheaves commutes with base change.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Lemma 1.1, p. 135 (PDF p. 151): the trace mapping f_*f^*F → F of a quasi-finite flat morphism, Σ n(β)·s_β on stalks. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_83.hex_32.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceHeavy
import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.TraceFormula.Additivity (sqPullIso)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
local notation "PB" => smallEtalePullback
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.qfTrace_openFiniteModel_baseChange {U P Y U' P' Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
    [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
    {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')] (A : Ab.{1}) :
    (PB v).map ((qfTrace (openFiniteModel j p)).app (const Y A)) =
      higherDirectImageBaseChange hP 0 ((PB (j ≫ p) ⋙ shriek j).obj (const Y A)) ≫
        (higherDirectImage p' 0).map
          ((shriekCartesianIso j i u j' hJ).hom.app ((PB (j ≫ p)).obj (const Y A)) ≫
            (shriek j').map ((sqPullIso (j ≫ p) v (j' ≫ p') u
              (hJ.paste_vert hP).w.symm).hom.app (const Y A))) ≫
        (qfTrace (openFiniteModel j' p')).app ((PB v).obj (const Y A)) := by sorry
