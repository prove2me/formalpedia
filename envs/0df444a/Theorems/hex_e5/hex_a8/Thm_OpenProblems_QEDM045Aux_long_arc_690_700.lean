-- Prove2me | Theorems.hex_e5.hex_a8.Thm_OpenProblems_QEDM045Aux_long_arc_690_700
-- name    : OpenProblems.QEDM045Aux.long_arc_690_700
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:57:16.564673+00:00
-- url     : https://prove2.me/theorems/e5a85a54-4f26-5b26-ad0f-b32115444b07
-- title:
--   Symmetric ABC long return, rectangles 690 to 700
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 690 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 700, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 70 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_690_700 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(1008198665658055/17592186044416),(-4798516717074005/70368744177664),(1234190245190181/17592186044416)]
    let inA : R3 := ![(3334242713071151/4835703278458516698824704),(-516733385403241/604462909807314587353088),(4646600655865793/618970019642690137449562112)]
    let inB : R3 := ![(-5938857998211581/1208925819614629174706176),(7257960166930873/309485009821345068724781056),(711773075130181/151115727451828646838272)]
    let ix : R3 := ![(39760113924118967833906190883657022755078479224829194010624/115104587167504699846601052847145576055488686998509),(-102208876848326669405528467818212009352870054319558372622336/115104587167504699846601052847145576055488686998509),(41977465219668341370951081858179953028311000334475863261184/115104587167504699846601052847145576055488686998509)]
    let dst : R3 := ![(2070112331551005/35184372088832),(-1184332253552609/17592186044416),(1265342606386165/17592186044416)]
    let b0 : R3 := ![(544664781002533/151115727451828646838272),(-5288389106803297/4835703278458516698824704),(-8845407902427871/4835703278458516698824704)]
    let b1 : R3 := ![(-1108178772014499/151115727451828646838272),(-8924066805359863/1208925819614629174706176),(-2502618522147517/1208925819614629174706176)]
    let mx : R3 := ![(187472998328925430326676208451811435049228626047992332288/1104853874861004978186057317516508123366241150091),(-144710850211800866832827289548320647611304405256105885696/1104853874861004978186057317516508123366241150091),(-148092679152566764340718616735229259599572205702368722944/1104853874861004978186057317516508123366241150091)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
