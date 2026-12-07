-- Prove2me | Theorems.hex_ec.hex_38.Thm_EmulationSampling_simultaneous_two_sample_switch_bound
-- name    : EmulationSampling.simultaneous_two_sample_switch_bound
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-06T00:11:07.874677+00:00
-- url     : https://prove2.me/theorems/ec388d01-ebd3-5122-ad7d-5e2d83003be8
-- title:
--   A simultaneous two-sample error bound for readouts on ordered response bins
-- statement:
--   Fix an ordered grid of k+1 bins and two probability laws p and q. Draw N>0 and M>0 independent observations from p and q respectively, jointly under the product law. A Boolean readout a counts an arbitrary subset of the bins, and s(a) is the number of changes between adjacent bins. Let g(a) be its signed probability under p minus its probability under q, and let ĝ(a) be the corresponding difference of empirical frequencies. For every ε>0, prove that the probability of some a satisfying |ĝ(a)−g(a)|>s(a)ε is at most 2k exp(−2ε²/(1/N+1/M)). The same two samples are used for all readouts, and p and q may differ.
-- source:
--   Finite ordered-grid exercise extending the fixed-event two-sample application of W. Hoeffding, Probability Inequalities for Sums of Bounded Random Variables (1963), Section 2, Theorem 2 and Corollary, https://doi.org/10.1080/01621459.1963.10500830 . The simultaneous control scaled by each readout's adjacent switch count is part of this exercise.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators Classical

namespace EmulationSampling
theorem simultaneous_two_sample_switch_bound (k N M : Nat) (hN : 0 < N) (hM : 0 < M)
    (p q : Fin (k + 1) → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpsum : (∑ i, p i) = 1) (hqsum : (∑ i, q i) = 1) (ε : ℝ) (hε : 0 < ε) :
    let switches (a : Fin (k + 1) → Bool) := (Finset.univ.filter
      (fun j : Fin k => a j.castSucc ≠ a j.succ)).card
    let freq {m : Nat} (x : Fin m → Fin (k + 1)) (a : Fin (k + 1) → Bool) : ℝ :=
      ((Finset.univ.filter (fun j => a (x j) = true)).card : ℝ) / (m : ℝ)
    let gap (a : Fin (k + 1) → Bool) :=
      ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => a i = true), (p i - q i)
    (∑ x : Fin N → Fin (k + 1), ∑ y : Fin M → Fin (k + 1),
      if ∃ a : Fin (k + 1) → Bool,
          (switches a : ℝ) * ε < |(freq x a - freq y a) - gap a| then
        (∏ j, p (x j)) * (∏ j, q (y j)) else 0) ≤
      2 * (k : ℝ) * Real.exp (-(2 * ε ^ 2) / (1 / (N : ℝ) + 1 / (M : ℝ))) := by sorry
end EmulationSampling
