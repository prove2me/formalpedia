-- Prove2me | Theorems.hex_fd.hex_19.Thm_OpenProblems_QEDM045Aux_long_arc_230_240
-- name    : OpenProblems.QEDM045Aux.long_arc_230_240
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:10:45.305612+00:00
-- url     : https://prove2.me/theorems/fd190f0a-b9ea-5e42-ad44-f8ed87d4fe9e
-- title:
--   Symmetric ABC long return, rectangles 230 to 240
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 230 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 240, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 24 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_230_240 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(212115470905589/8796093022208),(-1764729161046509/70368744177664),(3361391299645801/140737488355328)]
    let inA : R3 := ![(-4710545442463903/2417851639229258349412352),(42005165974065/75557863725914323419136),(3291800781165315/4835703278458516698824704)]
    let inB : R3 := ![(-8052426423797925/1208925819614629174706176),(2907815108660713/302231454903657293676544),(713849673453139/75557863725914323419136)]
    let ix : R3 := ![(-708260852119904746387372549215836654109636083725094617088/1079593435703501848473562269465437040012059339017),(-288779059571451363553898378252766502134495042952258125824/1079593435703501848473562269465437040012059339017),(-205256270839270963585962738782926358636646382464504168448/1079593435703501848473562269465437040012059339017)]
    let dst : R3 := ![(3546346881463671/140737488355328),(-6975396923581913/281474976710656),(3580002075005451/140737488355328)]
    let b0 : R3 := ![(4526440785794775/38685626227668133590597632),(-7558621050529131/19342813113834066795298816),(3652913022700901/19342813113834066795298816)]
    let b1 : R3 := ![(-4679572170756389/302231454903657293676544),(2798543753724227/302231454903657293676544),(8778838168086665/1208925819614629174706176)]
    let mx : R3 := ![(-252847720199022175942062467146926544491632322048042205184/815385733117338527100451096170060639975610902391),(-1499068902781984026800744571575083735187904251855349219328/815385733117338527100451096170060639975610902391),(1372386961340543141639111013244256884590204455656450162688/815385733117338527100451096170060639975610902391)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
