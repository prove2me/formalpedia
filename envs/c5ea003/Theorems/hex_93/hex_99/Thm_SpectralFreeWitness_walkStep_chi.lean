-- Prove2me | Theorems.hex_93.hex_99.Thm_SpectralFreeWitness_walkStep_chi
-- name    : SpectralFreeWitness.walkStep_chi
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-13T04:52:33.249978+00:00
-- url     : https://prove2.me/theorems/9399d216-6e4f-4bd2-80ba-0e6f393f47a9
-- title:
--   Characters are eigenvectors.
-- statement:
--   **Characters are eigenvectors.** The eigenvalue is exactly `lazyEigen r M k`, the
--   quantity whose spectral gap is proved in `Algebra.SpectralFreeWitness`.
--
--   ```lean
--   theorem SpectralFreeWitness.walkStep_chi(r M k : ℕ) :
--       walkStep M (chi r k) = fun x => ((lazyEigen r M k : ℝ) : ℂ) * chi r k x := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Speculative/AutoResearch/SpectralFreeWitnessWalk.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Speculative/AutoResearch/SpectralFreeWitnessWalk.lean#L90

-- Thm stub generated from Speculative/AutoResearch/SpectralFreeWitnessWalk.lean
import Mathlib
import Definitions.hex_4d.hex_de.Def_Speculative_AutoResearch_SpectralFreeWitness
import Definitions.hex_e2.hex_3d.Def_Speculative_AutoResearch_SpectralFreeWitnessWalk
/-
# The dyadic diffusion operator: heat kernel = return probability

`Algebra.SpectralFreeWitness` defines the heat-kernel value `p_n(e)` *spectrally*,
as `(1/r) ∑_k μ_k^n`.  This file shows that this spectral definition is the genuine
`n`-step return probability of the half-lazy lacunary dyadic random walk, by

* introducing the diffusion (transition) operator
  `W f (x) = f x / 2 + (∑_{t ≤ M} (f (x + 2^t) + f (x - 2^t))) / (4 (M+1))`
  acting on `r`-periodic functions on the cycle `Z/rZ` (realised as functions `ℤ → ℂ`),
* proving that the additive characters `χ_k (x) = e^{2πi k x / r}` are eigenvectors
  of `W` with eigenvalues exactly the `lazyEigen r M k` of the spectral file
  (`walkStep_chi`),
* proving the discrete Fourier expansion of the periodic delta function
  (`sum_chi`: character orthogonality on `Z/rZ`),
* concluding `W^[n] δ (0) = p_n(e)` (`walk_return_eq_heatReturn`), and hence the
  fully operational statement of heat-kernel order recovery
  (`walk_recovers_order`): the *measured* return probability of the diffusion,
  after `8 (M+1)^2` steps, determines the order `r` by a single rounding.

No `sorry`, no `native_decide`.
-/


open SpectralFreeWitness

open Finset Real

/-! ## 1. The additive characters of the cycle -/





/-! ## 2. The diffusion operator -/

theorem SpectralFreeWitness.walkStep_chi(r M k : ℕ) :
    walkStep M (chi r k) = fun x => ((lazyEigen r M k : ℝ) : ℂ) * chi r k x := by sorry
