-- Prove2me | Theorems.hex_f8.hex_ad.Thm_OpenProblems_QEDM045Aux_long_arc_810_820
-- name    : OpenProblems.QEDM045Aux.long_arc_810_820
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:05:28.20752+00:00
-- url     : https://prove2.me/theorems/f8ad214d-740a-521b-8ba9-438dcdb24c3d
-- title:
--   Symmetric ABC long return, rectangles 810 to 820
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 810 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 820, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.473119852079, 2.473121852079]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 82 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_810_820 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(4802005630830545/70368744177664),(-5764601411569727/70368744177664),(1422707024494115/17592186044416)]
    let inA : R3 := ![(-8531538272945327/2417851639229258349412352),(-2454807959914079/1208925819614629174706176),(8541907154495019/4835703278458516698824704)]
    let inB : R3 := ![(-2102499222946521/1208925819614629174706176),(4251766678774179/604462909807314587353088),(728170835649219/302231454903657293676544)]
    let ix : R3 := ![(-110801717386037954974348610680476467012953459490742599680/590843728200717200899248247681569521395419836339),(-47464144255303184875748765851672175849436294767697723392/590843728200717200899248247681569521395419836339),(58589413672762529481134462430702845039176189080351277056/590843728200717200899248247681569521395419836339)]
    let dst : R3 := ![(4963062660051605/70368744177664),(-352898735114251/4398046511104),(5868366980832381/70368744177664)]
    let b0 : R3 := ![(2713084810841219/2417851639229258349412352),(-6514973620261937/9671406556917033397649408),(-90281544612747/151115727451828646838272)]
    let b1 : R3 := ![(-7705192230376799/2417851639229258349412352),(-3783485744799861/1208925819614629174706176),(6545551190581393/1208925819614629174706176)]
    let mx : R3 := ![(474869749579851096445195310768332094985465718065263017984/941106964639846373649740587863148190327166020033),(-564530223582727893080348671579649483588549692887742283776/941106964639846373649740587863148190327166020033),(-46812054792728716932459268186939164559751312426135453696/941106964639846373649740587863148190327166020033)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/281474976710656000000) : ℝ) (696121915716556788781/281474976710656000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
