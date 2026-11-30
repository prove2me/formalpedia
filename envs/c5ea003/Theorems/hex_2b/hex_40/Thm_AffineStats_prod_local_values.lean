-- Prove2me | Theorems.hex_2b.hex_40.Thm_AffineStats_prod_local_values
-- name    : AffineStats.prod_local_values
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T01:16:16.239031+00:00
-- url     : https://prove2.me/theorems/2b40cb95-e90a-41b0-916f-74d4b40edad2
-- title:
--   The product of the local factors `1` (at `x₀`), `m` (on `T \ {x₀}`) and `m+1`
-- statement:
--   The product of the local factors `1` (at `x₀`), `m` (on `T \ {x₀}`) and `m+1`
--   (off `T`).
--
--   ```lean
--   theorem AffineStats.prod_local_values(T : Finset α) (m : ℕ) {x₀ : α} (hx₀ : x₀ ∈ T)
--       (h : α → ℕ) (hh : ∀ x, h x = if x = x₀ then 1 else if x ∈ T then m else m + 1) :
--       (∏ x : α, h x) = m ^ (T.card - 1) * (m + 1) ^ (Fintype.card α - T.card) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Applications/AffineSubspaceStats/RandomConstruction.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Applications/AffineSubspaceStats/RandomConstruction.lean#L44

-- Thm stub generated from Applications/AffineSubspaceStats/RandomConstruction.lean
import Mathlib
import Definitions.hex_81.hex_7a.Def_Applications_AffineSubspaceStats_AffineStats
import Definitions.hex_45.hex_3e.Def_Applications_AffineSubspaceStats_RandomConstruction
/-
# Affine subspace statistics in `𝔽₂ⁿ`: the random construction for `s = 1`

This file continues the development of
`Catalog/Applications/AffineSubspaceStats/AffineStats.lean`, where the model
(random affine `d`-cubes in `𝔽₂ⁿ`, the statistic `cnt`, the probability `flatProb`)
is set up.

The paper's `s = 1` regime is governed by a *random* construction: keep each point of
`𝔽₂ⁿ` independently with probability `p`.  A `d`-flat `F` has `2^d` points, so it meets
such a random set in exactly one point with probability `2^d · p · (1-p)^{2^d - 1}`,
which is maximised at `p = 2^{-d}`, giving `(1 - 2^{-d})^{2^d - 1} → e^{-1}`.

We formalise this as a *counting* argument (no measure theory): instead of a random
subset we average over the `(m+1)^{2ⁿ}` colourings `g : 𝔽₂ⁿ → Fin (m+1)` and take
`A = g⁻¹(0)`, which realises `p = 1/(m+1)` exactly.  The combinatorial heart is
`AffineStats.card_exactly_one`: for a fixed set `T` of `t` points, exactly
`t · m^{t-1} · (m+1)^{|α| - t}` colourings vanish at exactly one point of `T`.

The main results are

* `AffineStats.exists_flatProb_one_ge` :
  `∃ A, λ(d+1,1) ≥ (2^{d+1}·m^{2^{d+1}-1} / (m+1)^{2^{d+1}}) · (1 - (2^{d+1}-1)/2ⁿ)`
  for every `m`;
* `AffineStats.exists_flatProb_one_ge_opt` : the choice `m + 1 = 2^{d+1}`, giving
  `λ(d+1,1) ≥ (1 - 2^{-(d+1)})^{2^{d+1}-1} · (1 - (2^{d+1}-1)/2ⁿ)`;
* `AffineStats.maxFlatProb_one_ge_limit` : hence
  `λ*(d+1,1) ≥ (1 - 2^{-(d+1)})^{2^{d+1}-1}`, which for `d = 0` is the exact value `1/2`
  and for every `d` beats the algebraic construction of
  `Catalog/Applications/AffineSubspaceStats/ExactProduct.lean` (e.g. `27/64` versus
  `3/8` for `2`-flats).
-/

open AffineStats

open Finset


variable {α : Type*} [Fintype α] [DecidableEq α]

theorem AffineStats.prod_local_values(T : Finset α) (m : ℕ) {x₀ : α} (hx₀ : x₀ ∈ T)
    (h : α → ℕ) (hh : ∀ x, h x = if x = x₀ then 1 else if x ∈ T then m else m + 1) :
    (∏ x : α, h x) = m ^ (T.card - 1) * (m + 1) ^ (Fintype.card α - T.card) := by sorry
