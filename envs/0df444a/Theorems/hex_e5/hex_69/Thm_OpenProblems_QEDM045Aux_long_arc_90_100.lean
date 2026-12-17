-- Prove2me | Theorems.hex_e5.hex_69.Thm_OpenProblems_QEDM045Aux_long_arc_90_100
-- name    : OpenProblems.QEDM045Aux.long_arc_90_100
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:54:45.691879+00:00
-- url     : https://prove2.me/theorems/e5693f03-6016-5a67-95bc-fb02b63286ea
-- title:
--   Symmetric ABC long return, rectangles 90 to 100
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 90 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 100, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 10 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_90_100 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(422690202949139/35184372088832),(-5124214624319819/562949953421312),(4451958436071523/562949953421312)]
    let inA : R3 := ![(4239805067416653/2417851639229258349412352),(6014616636627587/2417851639229258349412352),(6124779778498635/2417851639229258349412352)]
    let inB : R3 := ![(279584477290103/37778931862957161709568),(781460780698367/302231454903657293676544),(2551627704956761/1208925819614629174706176)]
    let ix : R3 := ![(-173652089525265437608726379714419946382655604996117102592/1079881540261219124499765128590263069914305353577),(256611533679062720409891693058197551496372486926321582080/1079881540261219124499765128590263069914305353577),(294512525682396945088340324916177507723501412224254083072/1079881540261219124499765128590263069914305353577)]
    let dst : R3 := ![(6503926131543171/562949953421312),(-3424545848982195/281474976710656),(6167440230136071/562949953421312)]
    let b0 : R3 := ![(-1004039384467579/604462909807314587353088),(525645254650861/604462909807314587353088),(3384050258250513/4835703278458516698824704)]
    let b1 : R3 := ![(-4475551132673895/604462909807314587353088),(2822746082438927/302231454903657293676544),(5079542284053529/604462909807314587353088)]
    let mx : R3 := ![(-263958198357830241706165889323896072054752164211981287424/266407850217977010263264259814377447438677490017),(-505454363854694729858060723500523348441677055149381517312/1332039251089885051316321299071887237193387450085),(-601088296269326660556841861193470433117168173134735474688/1332039251089885051316321299071887237193387450085)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
