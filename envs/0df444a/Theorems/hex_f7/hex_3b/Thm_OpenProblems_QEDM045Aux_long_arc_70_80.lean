-- Prove2me | Theorems.hex_f7.hex_3b.Thm_OpenProblems_QEDM045Aux_long_arc_70_80
-- name    : OpenProblems.QEDM045Aux.long_arc_70_80
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:56:17.747815+00:00
-- url     : https://prove2.me/theorems/f73b302e-6f85-5789-9a0d-dd6bf235a1a5
-- title:
--   Symmetric ABC long return, rectangles 70 to 80
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 70 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 80, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 8 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_70_80 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(2470689314469691/281474976710656),(-2931542291874507/562949953421312),(2735210949060119/281474976710656)]
    let inA : R3 := ![(1865397708719099/302231454903657293676544),(2696427038349947/2417851639229258349412352),(-1391956543485823/151115727451828646838272)]
    let inB : R3 := ![(-131610252136787/37778931862957161709568),(-4635658402575407/2417851639229258349412352),(-7003714126848793/19342813113834066795298816)]
    let ix : R3 := ![(3589823825974865297866037552819819688682483193980387328/203396993184518186517787484906973609111928030541),(-2744101444105260522085274946983517327707864183909384192/203396993184518186517787484906973609111928030541),(-20008321725421502310906290510964364293342451417334415360/203396993184518186517787484906973609111928030541)]
    let dst : R3 := ![(6152875807988893/562949953421312),(-8499362582477481/1125899906842624),(288701088297811/35184372088832)]
    let b0 : R3 := ![(2463673129832427/604462909807314587353088),(4623857741654179/2417851639229258349412352),(1472715704796485/604462909807314587353088)]
    let b1 : R3 := ![(-4302218186922411/9671406556917033397649408),(6934602521361255/9671406556917033397649408),(-7177823562691577/4835703278458516698824704)]
    let mx : R3 := ![(137085711067985182007362110487920965806319014963778158592/815242047361334120064664813781064786904144286427),(38477046615123169618811914991034034746719738897077633024/271747349120444706688221604593688262301381428809),(4892300854411507614289499990583308122061675845442863104/271747349120444706688221604593688262301381428809)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
