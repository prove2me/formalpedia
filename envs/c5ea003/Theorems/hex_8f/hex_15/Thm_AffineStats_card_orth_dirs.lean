-- Prove2me | Theorems.hex_8f.hex_15.Thm_AffineStats_card_orth_dirs
-- name    : AffineStats.card_orth_dirs
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T01:15:44.347374+00:00
-- url     : https://prove2.me/theorems/8f158848-5e8b-4e85-8cd7-8e0b299a6bc2
-- title:
--   For a fixed nonzero functional `a`, exactly a `2^{-d}` fraction of direction tuples
-- statement:
--   For a fixed nonzero functional `a`, exactly a `2^{-d}` fraction of direction tuples
--   are annihilated by `a ∘ π`.
--
--   ```lean
--   theorem AffineStats.card_orth_dirs(hmn : m ≤ n) (a : Vec m) (ha : a ≠ 0) :
--       2 ^ d * (univ.filter fun v : Fin d → Vec n =>
--           ∀ i, ∑ j, a j * proj hmn (v i) j = 0).card = 2 ^ (n * d) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Applications/AffineSubspaceStats/CodimSubspace.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Applications/AffineSubspaceStats/CodimSubspace.lean#L183

-- Thm stub generated from Applications/AffineSubspaceStats/CodimSubspace.lean
import Mathlib
import Definitions.hex_81.hex_7a.Def_Applications_AffineSubspaceStats_AffineStats
import Definitions.hex_bd.hex_7a.Def_Applications_AffineSubspaceStats_CodimSubspace
/-
# Affine subspace statistics in `𝔽₂ⁿ`: the codimension-`m` lower bound construction

This file continues the development of
`Catalog/Applications/AffineSubspaceStats/AffineStats.lean`, where the model
(random affine `d`-cubes in `𝔽₂ⁿ`, the statistic `cnt`, the probability `flatProb`)
is set up, and where the codimension-one case was computed exactly
(`AffineStats.hyperplane_flatProb`).

Here we treat arbitrary codimension `m`.  Let `A ⊆ 𝔽₂ⁿ` be the codimension-`m`
subspace `{x : x₀ = ⋯ = x_{m-1} = 0}` and let `F` be a uniformly random affine
`d`-cube.  Writing `π` for the projection onto the first `m` coordinates, the cube
`y ↦ c + ∑ yᵢvᵢ` meets `A` in exactly `2^{d-m}` points as soon as the linear map
`y ↦ ∑ yᵢ π(vᵢ)` is surjective, and surjectivity fails with probability at most
`(2^m - 1)/2^d` by a union bound over the nonzero linear functionals annihilating
the image.  Consequently, with `k = d - m`,

`P[|F ∩ A| = 2^k] ≥ 1 - 2^{-k} + 2^{-d}`,

which is the standard lower-bound construction `λ*(d, 2^k) ≥ 1 - 2^{-k}` for the
affine subspace statistics problem (with an explicit improvement `2^{-d}`).

The same argument applies verbatim to a union of `j` parallel flats of codimension `m`,
i.e. to `A = π⁻¹(S)` with `|S| = j`: the cube then meets `A` in exactly `j·2^{d-m}` points,
which gives the paper's lower-bound construction `λ*(d, j·2^k) ≥ 1 - 2^{-k}`
(`AffineStats.exists_flatProb_mul_pow_two_ge`).
-/

open AffineStats

open Finset


variable {n m d : ℕ}

theorem AffineStats.card_orth_dirs(hmn : m ≤ n) (a : Vec m) (ha : a ≠ 0) :
    2 ^ d * (univ.filter fun v : Fin d → Vec n =>
        ∀ i, ∑ j, a j * proj hmn (v i) j = 0).card = 2 ^ (n * d) := by sorry
