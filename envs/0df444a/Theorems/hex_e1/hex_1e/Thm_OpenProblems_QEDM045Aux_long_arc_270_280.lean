-- Prove2me | Theorems.hex_e1.hex_1e.Thm_OpenProblems_QEDM045Aux_long_arc_270_280
-- name    : OpenProblems.QEDM045Aux.long_arc_270_280
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:58:28.327094+00:00
-- url     : https://prove2.me/theorems/e11ec1c5-b92b-5e4c-9dc6-18e7137ece14
-- title:
--   Symmetric ABC long return, rectangles 270 to 280
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 270 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 280, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 28 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_270_280 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(8186513622068883/281474976710656),(-902935938320691/35184372088832),(3888232280656203/140737488355328)]
    let inA : R3 := ![(5938857998211581/1208925819614629174706176),(711773075130181/151115727451828646838272),(7257960166930873/309485009821345068724781056)]
    let inB : R3 := ![(-3334242713071151/4835703278458516698824704),(4646600655865793/618970019642690137449562112),(-516733385403241/604462909807314587353088)]
    let ix : R3 := ![(186269176382956444155774667175344338145627758334560633356288/2302091743350093973142959834466283132372177476383947),(295216621044667183283834425447354988180852749370382308343808/2302091743350093973142959834466283132372177476383947),(-49215404172741644840719263841598473213234581765965070991360/767363914450031324380986611488761044124059158794649)]
    let dst : R3 := ![(271044487653325/8796093022208),(-7799846160528005/281474976710656),(1868683079641865/70368744177664)]
    let b0 : R3 := ![(8301567247799203/4835703278458516698824704),(5215880738547955/1208925819614629174706176),(6500266864973881/1208925819614629174706176)]
    let b1 : R3 := ![(2679091974823577/604462909807314587353088),(3313018163882891/2417851639229258349412352),(-8494007367246739/38685626227668133590597632)]
    let mx : R3 := ![(-324210374618379688750591900758584593497191322660192124928/17187534765931122355675116696130398173034402604215),(1397776167715944015838847410674532644760163351784501280768/17187534765931122355675116696130398173034402604215),(2178477378706252512589289825123813084052197961188471996416/17187534765931122355675116696130398173034402604215)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
