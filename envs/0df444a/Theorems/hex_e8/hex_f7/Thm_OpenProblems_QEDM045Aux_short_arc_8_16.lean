-- Prove2me | Theorems.hex_e8.hex_f7.Thm_OpenProblems_QEDM045Aux_short_arc_8_16
-- name    : OpenProblems.QEDM045Aux.short_arc_8_16
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T20:58:01.598484+00:00
-- url     : https://prove2.me/theorems/e8f712ce-36c3-5105-a0d6-ffd467a4ae20
-- title:
--   Symmetric ABC short return, rectangles 8 to 16
-- statement:
--   Under the symmetric ABC flow, every continuous crossing of rectangle 8 from horizontal coordinate −1 to +1 has a closed subinterval that advances pointwise to a continuous crossing of rectangle 16. The parameter is preserved, and each advance lies in the exact rational interval in the statement, approximately [1.978495881663, 1.978497481663]. The centers, spanning vectors and horizontal rows specify these two lifted sections exactly. This is segment 2 of 16 in the short return with winding (2, −2, 2).
-- source:
--   Original eight-step transverse transport calculation for OpenProblems.QEDM045Aux.short_return, part of QED-M045 at https://floration.github.io/QED/#QED-M045.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem short_arc_8_16 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(2953133279947539/1125899906842624),(988562549294023/1125899906842624),(3866194945988753/1125899906842624)]
    let inA : R3 := ![(77521600096787/18889465931478580854784),(3079438229041571/604462909807314587353088),(-5582622810463377/604462909807314587353088)]
    let inB : R3 := ![(-2799087280936993/1208925819614629174706176),(-8438825122193507/4835703278458516698824704),(-8821011046758131/154742504910672534362390528)]
    let ix : R3 := ![(-104868828099858513792591693027220483524097911623254016000/11597828534983601135246821988771730779321599647173),(178462861898983480174227772247894029103935680591383494656/11597828534983601135246821988771730779321599647173),(-1203921388179036966767404392922452114663881545845072461824/11597828534983601135246821988771730779321599647173)]
    let dst : R3 := ![(1307879222756669/281474976710656),(-5700511084572825/4503599627370496),(8656779566727713/4503599627370496)]
    let b0 : R3 := ![(5454582764147405/1208925819614629174706176),(5118605420434265/2417851639229258349412352),(3260609066359035/1208925819614629174706176)]
    let b1 : R3 := ![(-3886252210758117/9671406556917033397649408),(391523546405503/604462909807314587353088),(-6483997651984187/4835703278458516698824704)]
    let mx : R3 := ![(30958789303788152077288983858299154068686073296674881536/203810810311088176869002310003938691709021968415),(26068182129367181787198578419180806576715400225736359936/203810810311088176869002310003938691709021968415),(3314872458563755601222751093599164293938827405278838784/203810810311088176869002310003938691709021968415)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc ((696121352766603367469/351843720888320000000) : ℝ) (696121915716556788781/351843720888320000000), Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
