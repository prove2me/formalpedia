-- Prove2me | Theorems.hex_f1.hex_c0.Thm_OpenProblems_QEDM045Aux_ten_crossings
-- name    : OpenProblems.QEDM045Aux.ten_crossings
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T19:06:44.651665+00:00
-- url     : https://prove2.me/theorems/f1c0a0eb-7b11-5b6f-8c22-8d219d9af2f6
-- title:
--   Symmetric ABC flow: transport of paths through ten transverse rectangles
-- statement:
--   For any symmetric ABC flow and any continuous path crossing the specified initial rectangle from horizontal coordinate −1 to +1, there is a closed subinterval of its parameter interval and a continuous path on that subinterval crossing the specified destination rectangle from −1 to +1. Each point of this second path is reached from the corresponding point of the original path in a time in [2.473119, 2.473122]. The time may depend on the parameter. The rational data in the statement specify both rectangles and their horizontal coordinates exactly. This is a finite segment of the proposed first branch for QED-M045.
-- source:
--   Explicit local calculation for OpenProblems.QEDM045.claim. Original reduction for QED-M045, https://floration.github.io/QED/#QED-M045. First ten steps of the proposed 128-step branch.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

namespace OpenProblems.QEDM045Aux
open OpenProblems.QEDM045
theorem ten_crossings (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p : R3 := ![(2652839157010665/1125899906842624),(3476234512995255/2251799813685248),(7013353389009475/2251799813685248)]
    let x : R3 := ![(3518400145354931/1801439850948198400000000),(-6543738066638963/7205759403792793600000000),(-4572521526693703/3602879701896396800000000)]
    let y : R3 := ![(-3518400145354931/281474976710656000000000),(-4572521526693703/562949953421312000000000),(-6543738066638963/1125899906842624000000000)]
    let m : R3 := ![(118991097591502042793835043851402372801963334041600000000/472743923897766407709217346316139545827191290989),(-292701788427560751870858877709934261642450278809600000000/1418231771693299223127652038948418637481573872967),(-358683226600268816676179000657269799822835266355200000000/1418231771693299223127652038948418637481573872967)]
    let q : R3 := ![(6449792780792069/2251799813685248),(5363439993692065/9007199254740992),(466738908996517/140737488355328)]
    let u : R3 := ![(1674316558612803/604462909807314587353088),(7269581680090719/1208925819614629174706176),(-7429839820987719/1208925819614629174706176)]
    let v : R3 := ![(-3782561531898521/2417851639229258349412352),(-6062100505837183/4835703278458516698824704),(-1589914719579737/4835703278458516698824704)]
    let n : R3 := ![(-451109314521989185022571167208858292276172796729491456/27176799313465582510252026833074734757446027157),(21200336325624293858740181156893272328898166746746191872/407651989701983737653780402496121021361690407355),(-48636638441944862848504546650493988250380971255904862208/407651989701983737653780402496121021361690407355)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p x y) ∧
        dot m (γ a - p) = -1 ∧ dot m (γ b - p) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect q u v) ∧
          dot n (δ l - q) = -1 ∧ dot n (δ w - q) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc (2.473119 : ℝ) 2.473122, Φ s (γ t) = δ t := by sorry
end OpenProblems.QEDM045Aux
