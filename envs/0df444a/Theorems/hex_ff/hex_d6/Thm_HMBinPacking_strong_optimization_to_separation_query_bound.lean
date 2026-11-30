-- Prove2me | Theorems.hex_ff.hex_d6.Thm_HMBinPacking_strong_optimization_to_separation_query_bound
-- name    : HMBinPacking.strong_optimization_to_separation_query_bound
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T15:21:20.361645+00:00
-- url     : https://prove2.me/theorems/ffd61ffd-773f-55f8-af17-6cfa7df368f6
-- title:
--   Polynomial-query strong separation from optimization by rounded polar ellipsoids
-- statement:
--   In dimension at least two, any strong optimization oracle for a finite rational polytope yields a deterministic adaptive strong separation test. Run the rational rounded ellipsoid recurrence and normalize each cut by the first nonzero coordinate of the returned point minus the membership query. There are at most 4(n+1)(Bn+1) optimizer calls for an explicit polynomial B in the dimension, vertex encoding bound, and query length. The theorem bounds every queried word and certifies the returned separating inequality.
-- source:
--   HMBinPacking Lemma 6, the Grötschel–Lovász–Schrijver optimization-to-separation reduction; EdgeSublinearMWIS.Main.rounded_ellipsoid_estimates for the rational updates.

import Mathlib
import Definitions.hex_d9.hex_3f.Def_HMBinPacking_Oracles
import Definitions.hex_37.hex_1d.Def_EdgeSublinearMWIS_Main_RationalEllipsoids

open Matrix
open ExponomialAssortment.FPTAS (encodeRat)
open EdgeSublinearMWIS.Main.GLS.EllipsoidSequence EdgeSublinearMWIS.Main.GLS.EllipsoidStateSize

namespace HMBinPacking

theorem strong_optimization_to_separation_query_bound {n : ℕ} (hn : 2 ≤ n) (V : Set (Fin n → ℚ)) (hV : V.Finite) (v : ℕ)
    (hv : ∀ x ∈ Set.extremePoints ℝ (convexHull ℝ (HMBinPacking.qCast '' V)),
      ∃ q : Fin n → ℚ, HMBinPacking.qCast q = x ∧ (HMBinPacking.encVec q).length ≤ v)
    (y : Fin n → ℚ) (opt : (Fin n → ℚ) → Fin n → ℚ)
    (hopt : ∀ u, HMBinPacking.qCast (opt u) ∈ convexHull ℝ (HMBinPacking.qCast '' V) ∧
      ∀ x ∈ convexHull ℝ (HMBinPacking.qCast '' V), HMBinPacking.qCast u ⬝ᵥ x ≤
        HMBinPacking.qCast u ⬝ᵥ HMBinPacking.qCast (opt u)) :
    let k := (n+1)*(n+1)+1+2*v*(n+1)
    let B := 6*(k+2*(HMBinPacking.encVec y).length+v+n+4)
    let N := thresholdSteps n B
    let cut := (fun p : Fin n → ℚ =>
      match (List.finRange n).find? (fun i => decide (p i ≠ y i)) with
      | none => fun (j : Fin n) => if j.val = 0 then (1:ℚ) else 0
      | some i => fun j => (p j - y j) / |p i - y i|)
    ∃ a : ℕ → Fin n → ℚ,
      (∀ j, a j = cut (opt (centers n a 0 j))) ∧
      (∀ j < N, (HMBinPacking.encVec (centers n a 0 j)).length ≤ n*(4*(stateHeight n N+1)+3)) ∧
      (HMBinPacking.qCast y ∈ convexHull ℝ (HMBinPacking.qCast '' V) ↔
        ∀ j < N, let u := centers n a 0 j; u ⬝ᵥ y ≤ u ⬝ᵥ opt u) ∧
      (∀ j < N, let u := centers n a 0 j
        u ⬝ᵥ opt u < u ⬝ᵥ y →
        HMBinPacking.IsSepAnswer (convexHull ℝ (HMBinPacking.qCast '' V)) y
          (false :: (HMBinPacking.encVec u ++ encodeRat (u ⬝ᵥ opt u)))) := by sorry

end HMBinPacking
