-- Prove2me | Theorems.hex_fa.hex_4e.Thm_RationalPolytope_dyadic_ball_of_strict_separators
-- name    : RationalPolytope.dyadic_ball_of_strict_separators
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T15:16:24.20495+00:00
-- url     : https://prove2.me/theorems/fa4ef124-5677-41b6-b896-cea49a040188
-- title:
--   A polynomial-bit-radius ball of strict separating objectives
-- statement:
--   Given an exterior rational query to a finite rational polytope with vertex encoding bound v, the unit ball contains an entire Euclidean ball of objectives strictly separating the query from every point of the polytope. Its dyadic radius is 2⁻ᴮ, with B an explicit polynomial in the dimension and the binary encoding lengths of the vertices and query, even for lower-dimensional polytopes.
-- source:
--   The polar ellipsoid reduction from strong optimization to strong separation in High-Multiplicity Bin Packing, Lemma 6.

import Mathlib
import Definitions.hex_85.hex_e4.Def_HMBinPacking_Encoding
import Definitions.hex_28.hex_54.Def_HMBinPacking_Casts

namespace RationalPolytope

theorem dyadic_ball_of_strict_separators {n : ℕ} (V : Set (Fin n → ℚ)) (hV : V.Finite) (v : ℕ)
    (hv : ∀ x ∈ Set.extremePoints ℝ (convexHull ℝ (HMBinPacking.qCast '' V)),
      ∃ q : Fin n → ℚ, HMBinPacking.qCast q = x ∧ (HMBinPacking.encVec q).length ≤ v)
    (y : Fin n → ℚ) (hy : HMBinPacking.qCast y ∉ convexHull ℝ (HMBinPacking.qCast '' V)) :
    let k := (n+1)*(n+1)+1+2*v*(n+1)
    let B := 6*(k+2*(HMBinPacking.encVec y).length+v+n+4)
    ∃ c : Fin n → ℝ, ∀ e : Fin n → ℝ, ∑ i, e i*e i ≤ (((2:ℝ)^B)⁻¹)^2 →
      (∑ i, (c i+e i)*(c i+e i) ≤ 1) ∧
      ∀ x ∈ convexHull ℝ (HMBinPacking.qCast '' V), 0 < ∑ i, (c i+e i)*((y i:ℝ)-x i) := by sorry

end RationalPolytope
