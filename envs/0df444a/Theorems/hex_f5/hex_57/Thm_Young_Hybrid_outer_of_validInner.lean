-- Prove2me | Theorems.hex_f5.hex_57.Thm_Young_Hybrid_outer_of_validInner
-- name    : Young.Hybrid.outer_of_validInner
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:40.489143+00:00
-- url     : https://prove2.me/theorems/f55728f3-62f2-536d-ba12-da70b964f0e3
-- title:
--   An admissible inner pair over o recovers o
-- statement:
--   An admissible inner pair over $o$ recovers $o$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Multiplicity`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Multiplicity.lean#L257-L265

import Definitions.hex_7f.hex_41.Def_Young_Hybrid_Multiplicity
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Mathlib

open Finset Real
open Young
open Young.Hybrid

theorem Young.Hybrid.outer_of_validInner {A B : Finset ℕ} (hA : 0 ∉ A) (hB : 0 ∉ B)
    {o : ℕ × ℕ × ℕ × ℕ × ℕ} (ho : o ∈ (A ×ˢ B).image fun x ↦ outer x.1 x.2) {x : ℕ × ℕ}
    (hx : validInner A B o x) : outer (x.1 * oX₁ o) (x.2 * oX₂ o) = o := by sorry
