-- Prove2me | Theorems.hex_f4.hex_d6.Thm_GRH_all_logarithmic_orders_for_centered_bilinear_and_rational_sums
-- name    : GRH.all_logarithmic_orders_for_centered_bilinear_and_rational_sums
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T07:52:50.178746+00:00
-- url     : https://prove2.me/theorems/f4d62c94-317c-58e1-b492-cf938cbb72f1
-- title:
--   Uniform bounds of every logarithmic order for centered bilinear and rational Möbius sums
-- statement:
--   For each k≥0, |B(q,a,N)| L(N)^k≤C(k)N for every modulus and every residue. Both the ordinary Fourier sum and the version changing sign after floor(sqrt(N)) satisfy |S(b/q,N)| L(N)^k≤C(k)qN. If q≤L(N)^A, both satisfy |S(b/q,N)| L(N)^k≤C(A,k)N. Every fixed logarithmic moment of the centered sum has a finite supremum.
-- source:
--   Supporting the centered Möbius bilinear bound requested at https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 . Extends the modulus-uniform one-logarithm estimate in https://prove2.me/submissions/1db30e97-b14e-4fbe-9d93-d2e234830de4 .

import Definitions.hex_9e.hex_07.Def_GRH_MoebiusLogMoments

open Finset Filter Topology GRH.LogarithmicMoebius GRH.AdditiveMoebiusSpectrum GRH.LogMoments

theorem GRH.all_logarithmic_orders_for_centered_bilinear_and_rational_sums :
    (∀ k : ℕ, ∃ C : ℝ, 0≤C ∧
      (∀ (q : ℕ) [NeZero q] (a : ZMod q) (N : ℕ), |GRH.centeredMoebiusBilinear q a N| * scale N^k ≤ C*N) ∧
      (∀ (q : ℕ) [NeZero q] (b N : ℕ) (s : Bool), ‖transform s N ((b:ℚ)/q)‖ * scale N^k ≤ C*q*N)) ∧
    (∀ A k : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ (q : ℕ) [NeZero q] (b N : ℕ) (s : Bool),
      (q:ℝ) ≤ scale N^A → ‖transform s N ((b:ℚ)/q)‖ * scale N^k ≤ C*N) ∧
    (∀ (q : ℕ) [NeZero q] (a : ZMod q) (k : ℕ), BddAbove (Set.range (coefficient q a k))) := by sorry
