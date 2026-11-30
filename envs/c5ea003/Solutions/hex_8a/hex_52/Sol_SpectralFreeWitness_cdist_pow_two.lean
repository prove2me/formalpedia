-- Prove2me | solution 1 for SpectralFreeWitness.cdist_pow_two
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-13T07:41:42.582357+00:00
-- url     : https://prove2.me/submissions/300d6189-ad8d-4657-802a-e9954dbd09e0

-- Sol generated from Speculative/AutoResearch/SpectralFreeWitness.lean
import Mathlib
import Definitions.hex_4d.hex_de.Def_Speculative_AutoResearch_SpectralFreeWitness
import Theorems.hex_ad.hex_5d.Thm_SpectralFreeWitness_cdist_double
/-
# The Spectral Free-Witness: Heat-Kernel Order Recovery

This file gives a complete, self-contained formal proof of the mechanism behind the
"heat-kernel free witness": the multiplicative order `r = ord_N(b)` is recovered
*exactly* from a **single** heat-kernel (return-probability) value of a half-lazy
random walk on the cyclic group `Z/rZ` with **lacunary dyadic** generators
`{±2^t : 0 ≤ t ≤ M}`, after `n = 8 (M+1)^2` diffusion steps, where `2^M ≥ N`.

The chain of results proved here:

* `cdist_double` — the *doubling step*: as long as the circle distance
  `d(x) = min (x % r) (r - x % r)` is below `r/4`, doubling `x` doubles `d`.
* `exists_dyadic_quarter` — the **doubling lemma**: for every `x ≢ 0 (mod r)`
  there is a dyadic shift `t ≤ M` (`r ≤ 2^M`) with `2^t x mod r ∈ [r/4, 3r/4]`.
* `cos_nonpos_of_cdist`, `dyadicEigen_le` — the resulting **spectral gap**:
  every nontrivial character eigenvalue satisfies `λ_k ≤ 1 - 1/(M+1)`, hence the
  half-lazy eigenvalue satisfies `0 ≤ μ_k ≤ 1 - 1/(2(M+1))`.
* `heatReturn_lower`, `heatReturn_upper` — the heat kernel at the identity
  satisfies `1/r ≤ p_n(e) ≤ 1/r + (1 - 1/(2(M+1)))^n`.
* `beta_pow_le` — the mixing estimate at the empirically observed step count
  `n = 8(M+1)^2`: the error is at most `1/(4N²)`.
* `round_one_div_of_close` — the rounding step.
* `heat_kernel_order_recovery` — **main theorem**: `round (1 / p_n(e)) = r`.
* `heat_kernel_recovers_orderOf` — the arithmetic corollary for the
  multiplicative order of a unit `b ∈ (Z/NZ)ˣ`.

Everything is unconditional; no `sorry`, no `native_decide`.
-/


open SpectralFreeWitness

open Finset Real

/-! ## 1. Circle distance and the doubling lemma -/


lemma cdist_pos_of_ne (r x : ℕ) (hr : 0 < r) (hx : x % r ≠ 0) : 0 < cdist r x := by
  have h : x % r < r := Nat.mod_lt _ hr
  simp only [cdist, lt_min_iff]
  omega





/-! ## 2. From the doubling lemma to a negative cosine -/


/-! ## 3. Spectral data of the lacunary dyadic walk -/











/-! ## 4. The heat kernel value at the identity -/



/-! ## 5. Mixing at `n = 8 (M+1)²` steps -/


/-! ## 6. Rounding recovers the order exactly -/


/-! ## 7. Main theorem: heat-kernel order recovery -/




open SpectralFreeWitness in
theorem solution(r x M : ℕ) (hr : 0 < r) (hx : x % r ≠ 0)
    (hstay : ∀ t ≤ M, 4 * cdist r (2 ^ t * x) < r) :
    ∀ t ≤ M, cdist r (2 ^ t * x) = 2 ^ t * cdist r x := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ n ih =>
      intro hn
      have hn' : n ≤ M := by omega
      have ihn := ih hn'
      have hpos : 0 < cdist r (2 ^ n * x) := by
        rw [ihn]
        exact Nat.mul_pos (pow_pos (by norm_num) n) (cdist_pos_of_ne r x hr hx)
      have hdb := cdist_double r (2 ^ n * x) hr (hstay n hn')
      have hrw : 2 ^ (n + 1) * x = 2 * (2 ^ n * x) := by ring
      rw [hrw, hdb, ihn]
      ring
