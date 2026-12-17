-- Prove2me | Theorems.hex_e7.hex_3c.Thm_OpenProblems_QEDM045Aux_long_arc_760_770
-- name    : OpenProblems.QEDM045Aux.long_arc_760_770
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:00:29.937653+00:00
-- url     : https://prove2.me/theorems/e73cf5e8-30ff-5b17-aadb-307c98bb0c44
-- title:
--   Symmetric ABC long return, rectangles 760 to 770
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 760 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 770, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 77 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_760_770 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(2284218724441723/35184372088832),(-2587286453947405/35184372088832),(1369500590783149/17592186044416)]
    let inA : R3 := ![(4539316005990595/2417851639229258349412352),(-3491937419706701/77371252455336267181195264),(-6843211639857405/4835703278458516698824704)]
    let inB : R3 := ![(-765276562022527/151115727451828646838272),(-6888328386397521/604462909807314587353088),(949707147196793/151115727451828646838272)]
    let ix : R3 := ![(1053696169535059799693536477668436104394703455724450611200/2900047534453974225798968817528688265174014967773),(-813187430838204181484376082835897929636809500991571361792/2900047534453974225798968817528688265174014967773),(-625462844563530650321676329559435161639296475428087136256/2900047534453974225798968817528688265174014967773)]
    let dst : R3 := ![(2294605215666711/35184372088832),(-650940586618123/8796093022208),(5534494615116779/70368744177664)]
    let b0 : R3 := ![(8897819042486193/604462909807314587353088),(-3870437850635315/604462909807314587353088),(-13418300513175/1180591620717411303424)]
    let b1 : R3 := ![(-1033675361302419/604462909807314587353088),(-18381909553537/18889465931478580854784),(-7044302961152597/9671406556917033397649408)]
    let mx : R3 := ![(123002148918707533581126957100676993520200097760756629504/4198267777558795668245286746902048000134682729639),(-101870585056747079155129434659929515773882270119188496384/4198267777558795668245286746902048000134682729639),(-152683637631147678963091246283297021778649158185973186560/4198267777558795668245286746902048000134682729639)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
