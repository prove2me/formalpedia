-- Prove2me | Theorems.hex_db.hex_89.Thm_MarkovScattering_ChebyshevChamber_sum_interiorNeighbors_sineMode
-- name    : MarkovScattering.ChebyshevChamber.sum_interiorNeighbors_sineMode
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:27:59.349811+00:00
-- url     : https://prove2.me/theorems/db891e3b-d577-5ca3-8612-7ab6579a0d76
-- title:
--   The sine multiplier on the bounded checkerboard grid
-- statement:
--   For integers $m,n$ and an odd-parity center $(a,b)$ with $0<a<m$ and $0<b<n$, take the even interior neighbors at Manhattan distance one. For each integer mode $(p,q)$, the sum of $\sin(pj\pi/m)\sin(q\ell\pi/n)$ over these neighbors $(j,\ell)$ equals the same mode at $(a,b)$ multiplied by $2\cos(p\pi/m)+2\cos(q\pi/n)$.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/0acd4c63359c500d2f4025db16610e1507165367/MarkovScattering/ChebyshevChamberCoefficients.lean#L107-L145

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_4c.hex_c8.Def_MarkovScattering_ChebyshevChamberCoefficients

open scoped BigOperators
open Real Polynomial.Chebyshev MarkovScattering.ChebyshevChamber

theorem MarkovScattering.ChebyshevChamber.sum_interiorNeighbors_sineMode (m n a b : ℤ) (k : ℤ × ℤ)
    (ha : 0 < a) (ha' : a < m) (hb : 0 < b) (hb' : b < n)
    (hodd : (a + b) % 2 = 1) :
    (∑ z ∈ interiorNeighbors m n a b, sineMode m n k z) =
      sineMultiplier m n k * sineMode m n k (a, b) := by sorry
