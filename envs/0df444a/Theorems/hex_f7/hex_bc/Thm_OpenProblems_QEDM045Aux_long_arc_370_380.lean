-- Prove2me | Theorems.hex_f7.hex_bc.Thm_OpenProblems_QEDM045Aux_long_arc_370_380
-- name    : OpenProblems.QEDM045Aux.long_arc_370_380
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T23:57:08.600485+00:00
-- url     : https://prove2.me/theorems/f7bc62d3-0bd5-5d65-be36-22bfce08bff8
-- title:
--   Symmetric ABC long return, rectangles 370 to 380
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 370 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 380, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.496386843812, 2.496388843812]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 38 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_370_380 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(5431703470410473/140737488355328),(-5160160717683639/140737488355328),(5471836963291709/140737488355328)]
    let inA : R3 := ![(6439411547388011/19342813113834066795298816),(-3529125346037725/9671406556917033397649408),(-5686311825935101/154742504910672534362390528)]
    let inB : R3 := ![(-3144422670087561/302231454903657293676544),(-1763820731576773/1208925819614629174706176),(3387080441507493/302231454903657293676544)]
    let ix : R3 := ![(1541694563122433729448653774514633978933701987828867530752/1645236339369618051275456058949788900685164824539),(-3204291727195437330833346199354788315580958134394085703680/1645236339369618051275456058949788900685164824539),(1014085832721580470226266478782428255444051635349103837184/1645236339369618051275456058949788900685164824539)]
    let dst : R3 := ![(5628951550666417/140737488355328),(-2528285929002231/70368744177664),(1426697398906431/35184372088832)]
    let b0 : R3 := ![(4325107814851433/2417851639229258349412352),(-748569703121019/1208925819614629174706176),(-2219303760628601/2417851639229258349412352)]
    let b1 : R3 := ![(-8917399156837985/604462909807314587353088),(-1035848864106089/75557863725914323419136),(-5963554666074483/1208925819614629174706176)]
    let mx : R3 := ![(725116965332409707850535244553782183255071487343328231424/2186276721910036150038698715357783869589394091901),(-570117337928596953611189479314180643913916124222235607040/2186276721910036150038698715357783869589394091901),(-584119484966988202811958556607028866232342232402273239040/2186276721910036150038698715357783869589394091901)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((87833803590363926793/35184372088832000000) : ℝ) (87833873959108104457/35184372088832000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
