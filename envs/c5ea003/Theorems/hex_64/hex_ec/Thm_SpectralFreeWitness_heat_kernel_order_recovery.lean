-- Prove2me | Theorems.hex_64.hex_ec.Thm_SpectralFreeWitness_heat_kernel_order_recovery
-- name    : SpectralFreeWitness.heat_kernel_order_recovery
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-13T04:51:47.938493+00:00
-- url     : https://prove2.me/theorems/64ec9763-e8dc-411e-a191-cec32868fac1
-- title:
--   Heat-kernel order recovery.
-- statement:
--   **Heat-kernel order recovery.** Let `r ≤ N` be the order of the base and let
--   `M` satisfy `N ≤ 2^M` (e.g. `M = ⌊log₂ N⌋ + 1`). After `n = 8 (M+1)²` half-lazy
--   diffusion steps on the lacunary dyadic Cayley graph of `Z/rZ`, the *single* heat
--   kernel value at the identity determines `r` exactly:
--   `round (1 / p_n(e)) = r`.
--
--   ```lean
--   theorem SpectralFreeWitness.heat_kernel_order_recovery(N r M : ℕ) (hr : 0 < r) (hrN : r ≤ N) (hM : N ≤ 2 ^ M) :
--       round (1 / heatReturn r M (8 * (M + 1) ^ 2)) = (r : ℤ) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Speculative/AutoResearch/SpectralFreeWitness.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Speculative/AutoResearch/SpectralFreeWitness.lean#L364

-- Thm stub generated from Speculative/AutoResearch/SpectralFreeWitness.lean
import Mathlib
import Definitions.hex_4d.hex_de.Def_Speculative_AutoResearch_SpectralFreeWitness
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







/-! ## 2. From the doubling lemma to a negative cosine -/


/-! ## 3. Spectral data of the lacunary dyadic walk -/











/-! ## 4. The heat kernel value at the identity -/



/-! ## 5. Mixing at `n = 8 (M+1)²` steps -/


/-! ## 6. Rounding recovers the order exactly -/


/-! ## 7. Main theorem: heat-kernel order recovery -/

theorem SpectralFreeWitness.heat_kernel_order_recovery(N r M : ℕ) (hr : 0 < r) (hrN : r ≤ N) (hM : N ≤ 2 ^ M) :
    round (1 / heatReturn r M (8 * (M + 1) ^ 2)) = (r : ℤ) := by sorry
