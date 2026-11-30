-- Prove2me | Theorems.hex_92.hex_e5.Thm_mme_released_interior_boundary_all_mass_six_weight_rate
-- name    : mme_released_interior_boundary_all_mass_six_weight_rate
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-23T06:08:07.99708+00:00
-- url     : https://prove2.me/theorems/92e54c3f-ebf1-4026-a49e-31e9bd7be56e
-- title:
--   Every boundary cell attains its six-fold matrix weight
-- statement:
--   All released boundary cells, including empty cells, admit positive square-matrix extraction with the boundary entropy and letter-weight bound for every nonnegative tau. The full matrix exponent bound remains a separate obligation.
-- source:
--   Kernel-checked regional count identities and exact extraction with empty regions.

import Theorems.hex_e6.hex_46.Thm_mme_released_interior_boundary_all_mass_volume_rate
import Theorems.hex_90.hex_2a.Thm_mme_matrix_extraction_six_volume_weight
open BigOperators MME MME.TensorObj MME.CompleteSplit MME.RecursiveYZ
  MME.RecursiveYZ.Boundary MME.ReleasedInterior Filter
universe u

theorem mme_released_interior_boundary_all_mass_six_weight_rate
    (owner : Fin 6) (s : Fin 45) (hi : (seed owner s).boundary = [])
    (c : Cell 4 6 (parent s)) (z : Fin 3) (hz : (c.2.val z).val = 0)
    (delta : ℝ) (hdelta : 0 < delta) :
    ∃ B : Boundary.Profile 2
        (splitCount owner s c.1 c.2 + splitCount owner s c.1 (complement (parent_total s c.1) c.2)),
      (∀ i w, integerProfile owner s i c w = B.mu z i w) ∧
      ∀ᶠ k : ℕ in atTop, ∃ M : ℕ, 0 < M ∧
        (∀ (K : Type u) [Field K],
          TensorObj.Restrict (MMObj K M M M)
            (sixSymmetrization (CWCells.unbroken K 5 2
              (k * (splitCount owner s c.1 c.2 +
                splitCount owner s c.1 (complement (parent_total s c.1) c.2)))
              (Equiv.refl _) (fun _ => Unit.unit)
              (fun _ i => (c.2.val i).val)
              (fun i _ w => k * integerProfile owner s i c w)))) ∧
        ∀ tau : ℝ, 0 ≤ tau →
          Real.exp (6 * tau * ((k : ℝ) *
            (((splitCount owner s c.1 c.2 +
                splitCount owner s c.1 (complement (parent_total s c.1) c.2) : ℕ) : ℝ) *
              Real.log 2 * mme_modern_entropyBits
                (fun w ↦ (B.count w : ℝ) /
                  ((splitCount owner s c.1 c.2 +
                    splitCount owner s c.1 (complement (parent_total s c.1) c.2) : ℕ) : ℝ)) +
              ((∑ w, B.count w * ones w : ℕ) : ℝ) * Real.log 5 - delta))) ≤
            ((M * M * M : ℕ) : ℝ) ^ tau := by sorry
