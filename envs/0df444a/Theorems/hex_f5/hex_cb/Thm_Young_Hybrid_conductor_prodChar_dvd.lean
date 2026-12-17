-- Prove2me | Theorems.hex_f5.hex_cb.Thm_Young_Hybrid_conductor_prodChar_dvd
-- name    : Young.Hybrid.conductor_prodChar_dvd
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:47.639215+00:00
-- url     : https://prove2.me/theorems/f5cbff72-c58e-55c1-b17d-d2d29f8060a9
-- title:
--   Lemma conductor_prodChar_dvd (module Characters)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem conductor_prodChar_dvd {q p : ℕ} [NeZero q] [NeZero p] (χ : DirichletCharacter ℂ q)
--       (ψ : DirichletCharacter ℂ p) :
--       χ.conductor ∣ (prodChar χ ψ).conductor.lcm ψ.conductor
--   ```
--
--   It is used in the proofs of `Young.Hybrid.gcd_conductor_prodChar`, `Young.Hybrid.isPrimitive_prodChar`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Characters`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Characters.lean#L42-L53

import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Mathlib

open Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.conductor_prodChar_dvd {q p : ℕ} [NeZero q] [NeZero p] (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ p) :
    χ.conductor ∣ (prodChar χ ψ).conductor.lcm ψ.conductor := by sorry
