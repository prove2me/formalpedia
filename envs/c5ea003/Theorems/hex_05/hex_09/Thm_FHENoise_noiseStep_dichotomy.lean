-- Prove2me | Theorems.hex_05.hex_09.Thm_FHENoise_noiseStep_dichotomy
-- name    : FHENoise.noiseStep_dichotomy
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-17T20:54:46.076165+00:00
-- url     : https://prove2.me/theorems/05091151-5ad3-43b3-9b83-c157badbb3ee
-- title:
--   The bootstrapping dichotomy.
-- statement:
--   **The bootstrapping dichotomy.**  An invariant noise budget exists if and
--   only if the discriminant condition `4γD ≤ 1` holds.  Equivalently: a levelled
--   BGV/BFV scheme is unbounded-depth stable exactly when the relinearization
--   surcharge satisfies `D ≤ 1/(4γ)`; otherwise bootstrapping is unavoidable.
--
--   ```lean
--   theorem FHENoise.noiseStep_dichotomy{gamma D : ℝ} (hg : 0 < gamma) (hD : 0 ≤ D) :
--       (∃ Q, InvariantBudget gamma D Q) ↔ 4 * gamma * D ≤ 1 := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Cryptography/FHE/NoiseDichotomy.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Cryptography/FHE/NoiseDichotomy.lean#L161

-- Thm stub generated from Cryptography/FHE/NoiseDichotomy.lean
import Mathlib
import Definitions.hex_f8.hex_00.Def_Cryptography_FHE_NoiseDichotomy
import Definitions.hex_72.hex_eb.Def_Cryptography_FHE_NoiseGrowth

/-!
# The bootstrapping dichotomy: when is a levelled FHE scheme noise-stable?

Homomorphic multiplication followed by relinearization transforms the
(normalized) noise level `x` by the quadratic map

`noiseStep γ D x = γ · x² + D`,

where `γ ≥ 1` is the ring expansion factor and `D ≥ 0` is the key-switching
noise surcharge.  Everything about unbounded-depth evaluation is governed by the
orbit structure of this one-dimensional quadratic dynamical system, and the
governing quantity is the discriminant `1 - 4γD`.

## Main results

* `noiseStep_dichotomy` — **the dichotomy**: an invariant noise budget exists
  (i.e. `∃ Q ≥ 0, γQ² + D ≤ Q`) **iff** `4γD ≤ 1`.  There is no middle ground.
* `iterD_le_of_invariant` — inside the stable regime the noise never leaves the
  invariant interval, at *any* multiplicative depth: no bootstrapping needed.
* `noiseFixedPoint_spec` — the explicit stable budget
  `Q = (1 - √(1 - 4γD)) / (2γ)`, an exact fixed point, with `Q ≤ 1/(2γ)`.
* `iterD_ge_linear` and `exists_depth_exceeding` — **bootstrapping necessity**:
  when `4γD > 1` the noise grows at least linearly with slope
  `c = D - 1/(4γ) > 0`, so *every* decryption radius is exceeded after finitely
  many levels, and an explicit depth bound is given.
* `sqChain_noise_eq_iterD` — sharpness: over `ℤ` the recursion is *attained*, so
  the dichotomy is not an artefact of lossy bounding.
* `unbounded_depth_correct` / `bootstrap_needed_at_depth` — the two sides of the
  dichotomy transported back to statements about decrypting circuits.
-/

open FHENoise

-- open removed: section is not a namespace

noncomputable section

/-! ## 1. The quadratic noise map and its orbits -/







/-! ## 2. The stable regime -/





/-! ## 3. The unstable regime -/

theorem FHENoise.noiseStep_dichotomy{gamma D : ℝ} (hg : 0 < gamma) (hD : 0 ≤ D) :
    (∃ Q, InvariantBudget gamma D Q) ↔ 4 * gamma * D ≤ 1 := by sorry
