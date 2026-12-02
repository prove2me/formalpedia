-- Prove2me | Theorems.hex_dc.hex_b7.Thm_moebius_partialSum_of_mertens_bound
-- name    : moebius_partialSum_of_mertens_bound
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-12-01T20:49:34.150578+00:00
-- url     : https://prove2.me/theorems/dcb704aa-d953-564c-be78-ca2a1f297e7a
-- title:
--   Ordered Möbius Dirichlet partial sums from a Mertens growth bound
-- statement:
--   The classical Mertens bound for every positive epsilon implies convergence of the ordered Möbius Dirichlet partial sums for any real exponent above one half.
-- source:
--   Desenvolvimento RH; Mathlib.NumberTheory.LSeries.SumCoeff (Xavier Roblot, Apache-2.0)

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff

open Finset Filter MeasureTheory Topology Complex Asymptotics

theorem moebius_partialSum_of_mertens_bound (σ : ℝ) (hσ : 1/2 < σ)
    (hM : ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ ↦ ∑ n ∈ Icc 1 N, (ArithmeticFunction.moebius n : ℝ)) =O[atTop]
      fun N ↦ (N : ℝ) ^ (1/2 + ε)) :
    ∃ L : ℝ, Tendsto (fun N : ℕ ↦ ∑ n ∈ Icc 1 N,
      (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) ^ (-σ)) atTop (𝓝 L) := by sorry
