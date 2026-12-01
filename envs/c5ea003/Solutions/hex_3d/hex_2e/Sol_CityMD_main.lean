-- Prove2me | solution 1 for CityMD.main
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T00:12:53.420653+00:00
-- url     : https://prove2.me/submissions/1ac09e6b-b7c3-453d-a89c-be9aab2d3a99

import Mathlib
import Definitions.hex_b2.hex_cf.Def_CityMD
import Theorems.hex_b9.hex_a2.Thm_CityMD_cr
import Theorems.hex_22.hex_b7.Thm_CityMD_shaPad_suffixFree

open Cryptography.MerkleDamgard CityMD

/-- Merkle–Damgård with MD-strengthening padding (`w`-bit blocks, `ℓ`-bit length
field) is collision resistant if the compression family is. -/
theorem solution {K S : Type} [Fintype K] [DecidableEq S] [Inhabited S]
    (w ℓ : ℕ) (hw : 0 < w) (iv : S) :
    ∃ E : List (Fin w → Bool) → List (Fin w → Bool) →
        OComp (S × (Fin w → Bool)) S ((S × (Fin w → Bool)) × (S × (Fin w → Bool))),
      ∀ (f : K → S → (Fin w → Bool) → S) (A : K → {m : List Bool // m.length < 2 ^ ℓ} ×
          {m : List Bool // m.length < 2 ^ ℓ}),
        (∀ k, (E (shaPad w ℓ (A k).1.1) (shaPad w ℓ (A k).2.1)).queries (uncurried (f k)) ≤
          (shaPad w ℓ (A k).1.1).length + (shaPad w ℓ (A k).2.1).length) ∧
        advCR (fun k => mdHash (f k) iv fun m : {m : List Bool // m.length < 2 ^ ℓ} =>
            shaPad w ℓ m.1) A ≤
          advCR (fun k => uncurried (f k))
            (fun k => (E (shaPad w ℓ (A k).1.1) (shaPad w ℓ (A k).2.1)).run
              (uncurried (f k))) := by
  haveI : Inhabited (Fin w → Bool) := ⟨fun _ => false⟩
  exact CityMD.cr (K := K) _ (CityMD.shaPad_suffixFree w ℓ hw) iv
