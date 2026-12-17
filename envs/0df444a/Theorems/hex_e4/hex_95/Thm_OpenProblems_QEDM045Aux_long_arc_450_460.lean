-- Prove2me | Theorems.hex_e4.hex_95.Thm_OpenProblems_QEDM045Aux_long_arc_450_460
-- name    : OpenProblems.QEDM045Aux.long_arc_450_460
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:02:35.810068+00:00
-- url     : https://prove2.me/theorems/e49514d0-b604-5a4e-8e31-3e6a19d12c5a
-- title:
--   Symmetric ABC long return, rectangles 450 to 460
-- statement:
--   For every symmetric ABC flow, each left-to-right crossing of transverse rectangle 450 has a closed subinterval that advances to a continuous left-to-right crossing of rectangle 460, preserving the path parameter. The flight time at each parameter belongs to the exact rational interval in the statement, approximately [2.496386843812, 2.496388843812]. The spanning vectors and horizontal rows specify the two lifted sections. This is segment 46 of 96 in the long return with winding (13, −15, 15).
-- source:
--   Original finite transport calculation for OpenProblems.QEDM045Aux.long_return, supporting QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem long_arc_450_460 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(6514080003131651/140737488355328),(-5990603420380035/140737488355328),(6658810296654877/140737488355328)]
    let inA : R3 := ![(2453015252228873/302231454903657293676544),(-1818795988044781/302231454903657293676544),(-2175980861535335/604462909807314587353088)]
    let inB : R3 := ![(-4095557061503355/1208925819614629174706176),(-888114368498305/604462909807314587353088),(-7092031181877905/4835703278458516698824704)]
    let ix : R3 := ![(43108842490040080053414441322689692025639419236895948800/852274033293502676795295505985684988399673075727),(-59679481362317253361258743457668883005009503288733728768/852274033293502676795295505985684988399673075727),(-39791316568823626899332016987874159388698363515828699136/852274033293502676795295505985684988399673075727)]
    let dst : R3 := ![(6388712383235257/140737488355328),(-2975675943804987/70368744177664),(1709075652039079/35184372088832)]
    let b0 : R3 := ![(2003500468463987/302231454903657293676544),(-1738915958041501/302231454903657293676544),(3258149737034003/302231454903657293676544)]
    let b1 : R3 := ![(-7534992179676093/9671406556917033397649408),(-1635236100650235/9671406556917033397649408),(-6084596952580815/9671406556917033397649408)]
    let mx : R3 := ![(-423066343998715830875129963326446475509842023809024000/19488272105418509598148162206563842478684180923),(-7665660972474194651840574591745109390073009971134464/77642518348280914733658016759218495931012673),(1041010308130468289503856603693179500171548050866569216/19488272105418509598148162206563842478684180923)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((87833803590363926793/35184372088832000000) : ℝ) (87833873959108104457/35184372088832000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
