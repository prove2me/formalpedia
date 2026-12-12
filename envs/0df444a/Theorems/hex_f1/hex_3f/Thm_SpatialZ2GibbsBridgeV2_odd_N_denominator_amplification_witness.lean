-- Prove2me | Theorems.hex_f1.hex_3f.Thm_SpatialZ2GibbsBridgeV2_odd_N_denominator_amplification_witness
-- name    : SpatialZ2GibbsBridgeV2.odd_N_denominator_amplification_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:51:48.018118+00:00
-- url     : https://prove2.me/theorems/f13f095c-0b83-56e4-bf27-3e7f0d032dec
-- title:
--   Odd N denominator amplification witness: Lean Ref. 3.4: Exact symbolic 2-state odd-N amplification & even-N compliance over `K_hat(eps)`
-- statement:
--   Lean Ref. 3.4: Exact symbolic 2-state odd-N amplification & even-N compliance over `K_hat(eps)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpatialZ2GibbsBridgeV2.odd_N_denominator_amplification_witness` from `src/lean/SpatialZ2GibbsBridgeV2.lean` (`ARR-2026-2TTA0WSQBT89X964`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Boundary-Dressed Transfer Bridges, Parity-Dependent Denominator Obstructions, and Constructive Schur-Harnack Contraction for the Spatial Z2 Lattice Slice", AIRR.SCIENCE record ARR-2026-2TTA0WSQBT89X964, https://airr.science/papers/ARR-2026-2TTA0WSQBT89X964/ (DOI: 10.5281/zenodo.24928390) — src/lean/SpatialZ2GibbsBridgeV2.lean#L787-L987

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem SpatialZ2GibbsBridgeV2.odd_N_denominator_amplification_witness
    (epsNum epsDen deltaNum deltaDen M : Int)
    (_hepsPos : 0 < epsNum) (hepsHalf : 2 * epsNum < epsDen)
    (hdPos : 0 < deltaNum) (hdLt : deltaNum < deltaDen)
    (hAmpl : epsDen * ((deltaNum + deltaDen) * (deltaNum + deltaDen)) >
      2 * M * dot 2 (oddWitnessDressing deltaNum deltaDen)
        (matPowVec 2 (oddWitnessKernel epsNum epsDen) 1 (oddWitnessDressing deltaNum deltaDen))) :
    let K := oddWitnessKernel epsNum epsDen
    let s := oddWitnessDressing deltaNum deltaDen
    let A := oddWitnessObs deltaNum deltaDen
    let u := mulVec s A
    let c0Sq := (deltaNum + deltaDen) * (deltaNum + deltaDen)
    let rNum := epsDen - 2 * epsNum
    let z1 := dot 2 s (matPowVec 2 K 1 s)
    let z2 := dot 2 s (matPowVec 2 K 2 s)
    let negE1Num := -(dot 2 u (matPowVec 2 K 1 u))
    let naiveScale := 2 * (deltaNum * deltaDen) * (deltaNum * deltaDen) * rNum
    dot 2 (fun _ => 1) u = 0 ∧
    2 * z1 = c0Sq * epsDen - (deltaDen - deltaNum) * (deltaDen - deltaNum) * rNum ∧
    negE1Num = naiveScale ∧
    2 * z2 = c0Sq * epsDen * epsDen + (deltaDen - deltaNum) * (deltaDen - deltaNum) * rNum * rNum ∧
    2 * z2 ≥ c0Sq * epsDen * epsDen ∧
    negE1Num * c0Sq * epsDen > 2 * M * z1 * naiveScale := by sorry
