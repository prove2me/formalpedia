-- Prove2me | Theorems.hex_e1.hex_2e.Thm_Annulus_strip_cover
-- name    : Annulus.strip_cover
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:33.51624+00:00
-- url     : https://prove2.me/theorems/e12ed458-e956-519a-93ae-1a971ff4a6bb
-- title:
--   Annulus: strip cover
-- statement:
--   The strip around `ℓ_k` near the origin is contained in the enlarged strip around `ℓ_j`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Select.lean#L26-L134
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Select.lean#L26-L134

module
public import Definitions.hex_f8.hex_7d.Def_PlanksLean_Overlap_Carrier
public import Definitions.hex_e3.hex_a1.Def_PlanksLean_Overlap_Select
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
set_option maxHeartbeats 2000000

theorem Annulus.strip_cover {Pj Pk : Plank} {σj σk sj sk r : ℝ} (hσj : σj = 1 ∨ σj = -1)
    (hσk : σk = 1 ∨ σk = -1) (hk : |Pk.mid| ≤ 7 / 100 * kRho) (hsk0 : 0 ≤ sk)
    (hskj : sk ≤ sj) (hr : r ≤ kRho / 2000)
    (hnear : Pj.ang Pk ≠ 0 → ‖Pj.crossPt Pk‖ ≤ kRho → |inner ℝ (J Pj.n) Pk.n| ≤ sj)
    (hmeet : (carrierBand Pj σj (7 / 100 * kRho * sj) ∩
      carrierBand Pk σk (7 / 100 * kRho * sk)).Nonempty)
    {x : Plane} (hx : ‖x‖ ≤ r) (hxk : |inner ℝ x Pk.n - Pk.mid| ≤ 7 / 100 * kRho * sk) :
    |inner ℝ x Pj.n - Pj.mid| ≤ 6 / 5 * kRho * sj := by sorry
