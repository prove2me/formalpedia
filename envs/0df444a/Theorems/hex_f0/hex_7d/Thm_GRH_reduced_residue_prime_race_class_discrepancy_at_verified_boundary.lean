-- Prove2me | Theorems.hex_f0.hex_7d.Thm_GRH_reduced_residue_prime_race_class_discrepancy_at_verified_boundary
-- name    : GRH.reduced_residue_prime_race_class_discrepancy_at_verified_boundary
-- status  : Open
-- author  : @scuba8684
-- created : 2026-11-28T06:21:44.941691+00:00
-- url     : https://prove2.me/theorems/f07dc087-2ae6-5dd5-b82a-01157bc3bc02
-- title:
--   Prime-race discrepancies of individual reduced residue classes
-- statement:
--   For fixed modulus, subtract the mean mass of the reduced residue classes from the weight of a single class. At the verified exponent 0.8749570698 the absolute discrepancy, multiplied by Euler’s totient, is bounded uniformly over the reduced class, starting height and cutoff.
-- source:
--   Fourier inversion for the quartic race https://prove2.me/theorems/d8857c0f-d02a-402d-b93e-dc0dbad95a3e.

import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

theorem GRH.reduced_residue_prime_race_class_discrepancy_at_verified_boundary (q : ℕ) [NeZero q] :
    let w := fun k M p : ℕ => Real.log p*((k:ℝ)/(max k p:ℕ)-(k:ℝ)/M)
    let A := fun (a : ZMod q) (k M : ℕ) => ∑ p ∈ range (M+1) with p.Prime,
      if a = (p:ZMod q) then w k M p else 0
    let U := fun k M : ℕ => ∑ p ∈ range (M+1) with p.Prime,
      if IsUnit (p:ZMod q) then w k M p else 0
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ZMod q, IsUnit a → ∀ k M : ℕ, 2 ≤ k → k ≤ M →
      |(q.totient:ℝ)*A a k M-U k M| ≤ C*(k:ℝ)^(0.8749570698:ℝ) := by sorry
