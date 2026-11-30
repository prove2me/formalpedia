-- Prove2me | solution 1 for AffineStats.card_sym_diff_pairs
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T20:38:45.978502+00:00
-- url     : https://prove2.me/submissions/7ec4f529-3005-4963-ad47-5cf6ba04448b

-- Sol generated from Applications/AffineSubspaceStats/AffineStats.lean
import Mathlib
import Definitions.hex_81.hex_7a.Def_Applications_AffineSubspaceStats_AffineStats
import Theorems.hex_3d.hex_4d.Thm_AffineStats_card_Vec
import Theorems.hex_c1.hex_73.Thm_AffineStats_vadd_self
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







/-- Translation is a bijection of `𝔽₂ⁿ`. -/
lemma card_translate (c : Vec n) (T : Finset (Vec n)) :
    (univ.filter fun u : Vec n => c + u ∈ T).card = T.card := by
  refine Finset.card_nbij' (fun u => c + u) (fun a => c + a) ?_ ?_ ?_ ?_ <;>
    intro a ha <;> simp_all [← add_assoc, vadd_self]








variable {n d : ℕ}





variable {n d : ℕ}





variable {n d : ℕ}









variable {n d : ℕ}







































open AffineStats in
theorem solution(S : Finset (Vec n)) :
    (univ.filter fun p : Vec n × Vec n => ¬ ((p.1 ∈ S) ↔ (p.1 + p.2 ∈ S))).card
      = 2 * (S.card * (2 ^ n - S.card)) := by
  have hcardV : Fintype.card (Vec n) = 2 ^ n := card_Vec n
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have inner : ∀ c : Vec n, (∑ u : Vec n, if ¬ ((c ∈ S) ↔ (c + u ∈ S)) then 1 else 0)
      = if c ∈ S then Sᶜ.card else S.card := by
    intro c
    rw [← Finset.card_filter]
    by_cases hc : c ∈ S
    · have h1 : (univ.filter fun u : Vec n => ¬ ((c ∈ S) ↔ (c + u ∈ S)))
          = univ.filter fun u : Vec n => c + u ∈ Sᶜ := by
        apply Finset.filter_congr; intro u _; simp [hc]
      rw [h1, card_translate, if_pos hc]
    · have h1 : (univ.filter fun u : Vec n => ¬ ((c ∈ S) ↔ (c + u ∈ S)))
          = univ.filter fun u : Vec n => c + u ∈ S := by
        apply Finset.filter_congr; intro u _; simp [hc]
      rw [h1, card_translate, if_neg hc]
  rw [Finset.sum_congr rfl (fun c _ => inner c)]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, smul_eq_mul, Finset.filter_univ_mem]
  rw [Finset.card_compl, hcardV]
  have h3 : (univ.filter fun c : Vec n => c ∉ S) = Sᶜ := by ext x; simp
  rw [h3, Finset.card_compl, hcardV]
  ring
