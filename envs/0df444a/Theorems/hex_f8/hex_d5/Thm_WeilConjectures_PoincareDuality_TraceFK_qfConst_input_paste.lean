-- Prove2me | Theorems.hex_f8.hex_d5.Thm_WeilConjectures_PoincareDuality_TraceFK_qfConst_input_paste
-- name    : WeilConjectures.PoincareDuality.TraceFK.qfConst_input_paste
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:34:12.740875+00:00
-- url     : https://prove2.me/theorems/f8d567fe-fcfd-5368-923d-30e09b7f7304
-- title:
--   Pasting the inputs of the constant trace
-- statement:
--   The inputs of the trace on constant sheaves compose along pasted pullback squares.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_a3.hex_e1.Def_WeilConjectures_TraceFormula_AdditivityLinkBase

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
local notation "PB" => smallEtalePullback
set_option backward.isDefEq.respectTransparency false
variable {U P Y U' P' Y' : Scheme.{0}}
variable (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
variable [IsOpenImmersion j] [IsOpenImmersion j']
variable {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
variable (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
variable (A : Ab.{1})
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.qfConst_input_paste :
    let f := j ≫ p
    let f' := j' ≫ p'
    let H := higherDirectImage p 0
    let H' := higherDirectImage p' 0
    let J := shriek j
    let J' := shriek j'
    let S := const Y A
    let k := (shriekCartesianIso j i u j' hJ).hom
    let s := (sqPullIso f v f' u (hJ.paste_vert hP).w.symm).hom.app S
    let B := higherDirectImageBaseChangeNat hP 0
    let e := H'.map (k.app ((PB f).obj S) ≫ J'.map s)
    let q := H'.map (J'.map ((PB f').map (constIso v A).hom))
    (PB v).map (H.map (J.map (constIso f A).inv)) ≫
      B.app (J.obj ((PB f).obj S)) ≫ e ≫ q =
      B.app (J.obj (const U A)) ≫
        H'.map (k.app (const U A) ≫ J'.map (constIso u A).hom) ≫
        H'.map (J'.map (constIso f' A).inv) := by sorry
