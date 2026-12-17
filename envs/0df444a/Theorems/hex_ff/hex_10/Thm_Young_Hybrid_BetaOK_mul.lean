-- Prove2me | Theorems.hex_ff.hex_10.Thm_Young_Hybrid_BetaOK_mul
-- name    : Young.Hybrid.BetaOK.mul
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:30.492923+00:00
-- url     : https://prove2.me/theorems/ff104e2b-bc47-5631-a100-beb9d55e0bcc
-- title:
--   Lemma BetaOK.mul (module BilCalc)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem BetaOK.mul {β ρ : ι → ℝ → ℂ} (h : BetaOK β) (hρ : ∀ j, Continuous (ρ j)) :
--       BetaOK fun j t ↦ β j t * ρ j t
--   ```
--
--   It is used in the proofs of `Young.Hybrid.bilBound_side`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `BilCalc`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/BilCalc.lean#L43-L45

import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}

theorem Young.Hybrid.BetaOK.mul {β ρ : ι → ℝ → ℂ} (h : BetaOK β) (hρ : ∀ j, Continuous (ρ j)) :
    BetaOK fun j t ↦ β j t * ρ j t := by sorry
