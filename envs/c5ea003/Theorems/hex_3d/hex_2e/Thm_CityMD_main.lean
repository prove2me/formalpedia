-- Prove2me | Theorems.hex_3d.hex_2e.Thm_CityMD_main
-- name    : CityMD.main
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T23:50:43.213662+00:00
-- url     : https://prove2.me/theorems/3d2e5010-eecd-58a2-94d4-a9add5602525
-- title:
--   MD strengthening is collision resistant
-- statement:
--   For $w>0$ there is a fixed black-box reduction $E$ such that for every keyed compression family $f$ on $w$-bit blocks and collision finder $A$ on messages shorter than $2^\ell$ bits, Merkle–Damgård with SHA-2 style padding satisfies $\mathrm{Adv}^{\mathrm{cr}}_{\mathrm{mdHash}}(A) \le \mathrm{Adv}^{\mathrm{cr}}_f(E\circ A)$, with $E$ making at most $|\mathrm{shaPad}\,m_1|+|\mathrm{shaPad}\,m_2|$ calls.

import Mathlib
import Definitions.hex_b2.hex_cf.Def_CityMD

open Cryptography.MerkleDamgard CityMD

/-- Merkle–Damgård with MD-strengthening padding (`w`-bit blocks, `ℓ`-bit length
field) is collision resistant if the compression family is. -/
theorem CityMD.main {K S : Type} [Fintype K] [DecidableEq S] [Inhabited S]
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
              (uncurried (f k))) := by sorry
