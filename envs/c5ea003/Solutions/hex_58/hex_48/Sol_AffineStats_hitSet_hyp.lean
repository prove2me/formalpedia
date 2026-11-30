-- Prove2me | solution 1 for AffineStats.hitSet_hyp
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T20:56:28.073321+00:00
-- url     : https://prove2.me/submissions/45c687c7-a8ae-46f5-84e7-3a22e688b85e

-- Sol generated from Applications/AffineSubspaceStats/AffineStats.lean
import Mathlib
import Definitions.hex_81.hex_7a.Def_Applications_AffineSubspaceStats_AffineStats
import Theorems.hex_0a.hex_0f.Thm_AffineStats_cnt_hyp_of_exists
import Theorems.hex_14.hex_5c.Thm_AffineStats_cnt_hyp_of_forall
/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/

/-!
# Affine subspace statistics in `𝔽₂ⁿ` : parity bounds

Motivated by the *affine subspace statistics problem* (the maximum, over `A ⊆ 𝔽₂ⁿ`, of
`P[|F ∩ A| = s]` for a uniformly random `d`-flat `F`), this file develops a fully finite,
self-contained model of the problem and proves sharp bounds for the *parity* statistic.

## The model

Instead of sampling a `d`-flat directly we sample an affine map `𝔽₂^d → 𝔽₂ⁿ`: a base point
`c` and direction vectors `v₀, …, v_{d-1}`, all uniform and independent. The associated
"affine `d`-cube" is the multiset `{c + ∑ yᵢ vᵢ : y ∈ 𝔽₂^d}` and
`cnt A c v = #{y : c + ∑ yᵢ vᵢ ∈ A}` is the number of its points (with multiplicity) in `A`.
When `v₀, …, v_{d-1}` are linearly independent — which happens with probability
`1 - O(2^{d-n})` — the cube is exactly a `d`-flat and `cnt A c v = |F ∩ A|`. Hence all
`n → ∞` limits of the two models agree, and this model is the convenient one for finite
combinatorial arguments.

## Main results

* `AffineStats.sum_cnt` : the first moment, `E[cnt] = 2^d · |A| / 2ⁿ`.
* `AffineStats.flatProb_compl` : the duality `λ(d, s) = λ(d, 2^d - s)` obtained by
  complementing `A`.
* `AffineStats.oddProb_le_half` : **the parity bound.** For every `n`, every `d ≥ 1` and
  every `A ⊆ 𝔽₂ⁿ`, the probability that a random affine `d`-cube meets `A` in an odd
  number of points is at most `1/2`.
* `AffineStats.flatProb_le_half_of_odd` : consequently `λ(d, s) ≤ 1/2` for every *odd* `s`.
* `AffineStats.exists_oddProb_ge` : the bound `1/2` is asymptotically attained; averaging
  over all `A` produces a set with odd-intersection probability `≥ 1/2 - (2^d-1)/2^{n+1}`.
* `AffineStats.tendsto_maxOddProb` : hence `maxₐ P[|F ∩ A| odd] → 1/2` as `n → ∞`.
* `AffineStats.hyperplane_flatProb` : for the hyperplane `A = {x : x₀ = 0}` one has
  `P[|F ∩ A| = 2^{d-1}] = 1 - 2^{-d}` *exactly*; this is the `k = d-1` case of the
  standard lower-bound construction `λ*(d, j·2^k) ≥ 1 - 2^{-k}`.
* `AffineStats.exists_flatProb_gt_half` : the parity bound does **not** extend to even `s`.
* `AffineStats.tendsto_maxFlatProb_one` : `λ*(1, 1) = 1/2`, the `d = 1` instance of the
  exact determination of `λ*(d, 1)`.
* `AffineStats.flatProb_univ` : at `s = 2^d` the value is `1`, so the regime `s < 2^d` is
  essential in the formula `λ*(d, j·2^k) = 1 - 2^{-k}`.
* `AffineStats.maxOddProb_dim2_lt_half` : at `n = d = 2` the bound `1/2` is not attained,
  so `1/2` is a genuine limit rather than a finite-`n` maximum.
-/

open AffineStats

open Finset










variable {n d : ℕ}















variable {n d : ℕ}





variable {n d : ℕ}





variable {n d : ℕ}









variable {n d : ℕ}







































open AffineStats in
theorem solution(n d : ℕ) :
    hitSet (n + 1) (d + 1) (hyp n) (2 ^ d)
      = univ.filter fun p : Param (n + 1) (d + 1) => ∃ i, p.2 i 0 = 1 := by
  apply Finset.filter_congr
  intro p _
  constructor
  · intro hcnt
    by_contra hno
    push_neg at hno
    have hall : ∀ i, p.2 i 0 = 0 := by
      intro i
      have := hno i
      revert this
      generalize p.2 i 0 = t
      revert t
      decide
    rw [cnt_hyp_of_forall p.1 p.2 hall] at hcnt
    by_cases hc : p.1 0 = 0
    · rw [if_pos hc] at hcnt
      have : (2 : ℕ) ^ d < 2 ^ (d + 1) := by
        exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    · rw [if_neg hc] at hcnt
      have : 0 < (2 : ℕ) ^ d := Nat.two_pow_pos d
      omega
  · intro h
    exact cnt_hyp_of_exists p.1 p.2 h
