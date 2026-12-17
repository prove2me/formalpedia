-- Prove2me | Theorems.hex_ef.hex_3e.Thm_OpenProblems_QEDM045Aux_long_arc_770_780
-- name    : OpenProblems.QEDM045Aux.long_arc_770_780
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:00:31.160035+00:00
-- url     : https://prove2.me/theorems/ef3e170b-bca7-5c38-a07a-9fa2a3ca84b5
-- title:
--   Symmetric ABC long return, rectangles 770 to 780
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 770 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 780, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 78 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_770_780 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(2294605215666711/35184372088832),(-650940586618123/8796093022208),(5534494615116779/70368744177664)]
    let inA : R3 := ![(8897819042486193/604462909807314587353088),(-3870437850635315/604462909807314587353088),(-13418300513175/1180591620717411303424)]
    let inB : R3 := ![(-1033675361302419/604462909807314587353088),(-18381909553537/18889465931478580854784),(-7044302961152597/9671406556917033397649408)]
    let ix : R3 := ![(123002148918707533581126957100676993520200097760756629504/4198267777558795668245286746902048000134682729639),(-101870585056747079155129434659929515773882270119188496384/4198267777558795668245286746902048000134682729639),(-152683637631147678963091246283297021778649158185973186560/4198267777558795668245286746902048000134682729639)]
    let dst : R3 := ![(18177667639787/274877906944),(-2647833968910855/35184372088832),(5517648964536351/70368744177664)]
    let b0 : R3 := ![(7318275766322365/604462909807314587353088),(6216572891728327/302231454903657293676544),(-7186137441421513/604462909807314587353088)]
    let b1 : R3 := ![(-5712796693675971/19342813113834066795298816),(-6082202251596613/38685626227668133590597632),(-6860463445827901/38685626227668133590597632)]
    let mx : R3 := ![(16385677757226183047704609892940573491791944779957272576/3764269675219143049034225408139968128570119993455),(104197777513874382734602658036045302221076126514804686848/3764269675219143049034225408139968128570119993455),(-119666558231682395693209887216799413086288224614944342016/3764269675219143049034225408139968128570119993455)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
