-- Prove2me | Theorems.hex_db.hex_e1.Thm_Young_Hybrid_bilBound_smul
-- name    : Young.Hybrid.bilBound_smul
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:40.047483+00:00
-- url     : https://prove2.me/theorems/dbe18c55-dd4c-5e46-9126-3becce8c13e5
-- title:
--   Lemma bilBound_smul (module BilCalc)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem bilBound_smul {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} {B : ℝ} (z : ℂ) (h : BilBound J₁ J₂ S₁ S₂ K B) :
--       BilBound J₁ J₂ S₁ S₂ (fun j₁ t₁ j₂ t₂ ↦ z * K j₁ t₁ j₂ t₂) (‖z‖ * B)
--   ```
--
--   It is used in the proofs of `Young.Hybrid.bilBound_sep`, `Young.Hybrid.e1_family_bound`, `Young.Hybrid.e2_family_bound`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `BilCalc`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/BilCalc.lean#L188-L207

import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}
variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}

theorem Young.Hybrid.bilBound_smul {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} {B : ℝ} (z : ℂ) (h : BilBound J₁ J₂ S₁ S₂ K B) :
    BilBound J₁ J₂ S₁ S₂ (fun j₁ t₁ j₂ t₂ ↦ z * K j₁ t₁ j₂ t₂) (‖z‖ * B) := by sorry
