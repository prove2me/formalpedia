-- Prove2me | Theorems.hex_e8.hex_d7.Thm_RomanivSagan2026_hom_image
-- name    : RomanivSagan2026.hom_image
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T01:49:29.262491+00:00
-- url     : https://prove2.me/theorems/e8d7efeb-f5f5-5e8f-aa4c-9af5dcf4e0d0
-- title:
--   Proposition 1(2): strong clearness passes to unital homomorphic images
-- statement:
--   If $f:R\to S$ is a surjective ring homomorphism and every element of $R$ is in $\mathrm{SClear}_{ur}$ (respectively $\mathrm{SClear}_{sr}$), then so is every element of $S$.
-- source:
--   O. Romaniv, A. Sagan, Strongly clear rings and strongly clear matrices over local rings and integral domains, arXiv:2612.05413v1 (2026), Section 2, Proposition 1(2)

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

namespace RomanivSagan2026

open Matrix

theorem hom_image {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) :
    ((∀ a : R, IsSClearUR a) → ∀ b : S, IsSClearUR b) ∧
    ((∀ a : R, IsSClearSR a) → ∀ b : S, IsSClearSR b) := by sorry

end RomanivSagan2026
