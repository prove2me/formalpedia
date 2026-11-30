-- Prove2me | Theorems.hex_e9.hex_af.Thm_NullConePrefix_five_signed_prefix_limits
-- name    : NullConePrefix.five_signed_prefix_limits
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T01:24:26.586719+00:00
-- url     : https://prove2.me/theorems/e9af9c4e-3bef-43e8-a648-26bc0e3c6b29
-- title:
--   Five signed limits along the original SHIN09 prefix cuts
-- statement:
--   For equal positive weights and a swap phase of real part less than one, set D to the weight times the reference response. Put k+1 labels in the second band. First-band sizes k+1, 3k+1, 3k+3, 3k+5 and 7(k+1) give respectively positive infinity, D, zero, minus D, and negative infinity. Each family of projections converges strongly to the identity. Band ranks vary across the five original routes.
-- source:
--   SHIN09-git, phase 3, NullCone/Cutoffs.lean and Limits.lean at d2021a05c55554032f4e1e3c5272756366b8d54c. The repository credits Codex for its derivations. Independent proof from the accepted finite overlap identity, distinct from the equal-rank extension. https://github.com/SHIN09-git/null-cone-quantum-gravity-verification/blob/d2021a05c55554032f4e1e3c5272756366b8d54c/phase3/NullCone/Counterexample.lean

import Definitions.hex_3e.hex_b3.Def_NullConeWeightedSwap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Order.Filter.AtTopBot.Field

open Filter Finset NullCone.WeightedSwap
open scoped Topology

theorem NullConePrefix.five_signed_prefix_limits {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis (ℕ ⊕ ℕ) ℂ H) (w : ℝ) (z : ℂ) (hw : 0 < w) (hz : z.re < 1) :
    let amp := fun (m k : ℕ) => signedAmplitude w w z (range m) (range (k+1))
    let D := w * referenceResponse w w z
    (∀ f : ℕ → ℕ, (∀ k, k+1 ≤ f k) → ∀ x : H,
      Tendsto (fun k => ∑ i ∈ prefixCut (f k) (k+1), b.repr x i • b i) atTop (𝓝 x)) ∧
    0 < D ∧
    (∀ k : ℕ, amp (k+1) k = D*((k:ℝ)+1) ∧
      amp (3*k+1) k = D ∧ amp (3*k+3) k = 0 ∧ amp (3*k+5) k = -D ∧
      amp (7*(k+1)) k = -(2*D)*((k:ℝ)+1)) ∧
    Tendsto (fun k : ℕ => amp (k+1) k) atTop atTop ∧
    Tendsto (fun k : ℕ => amp (3*k+1) k) atTop (𝓝 D) ∧
    Tendsto (fun k : ℕ => amp (3*k+3) k) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ => amp (3*k+5) k) atTop (𝓝 (-D)) ∧
    Tendsto (fun k : ℕ => amp (7*(k+1)) k) atTop atBot := by sorry
