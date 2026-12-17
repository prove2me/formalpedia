-- Prove2me | Theorems.hex_df.hex_6f.Thm_Young_Hybrid_bilForm_base
-- name    : Young.Hybrid.bilForm_base
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:19.727508+00:00
-- url     : https://prove2.me/theorems/df6ff059-866c-5235-8ea6-d7ba05921058
-- title:
--   Lemma bilForm_base (module BilCalc)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem bilForm_base {κ : Type*} (P : Finset κ) (f : κ → ℂ) {Λ₁ : ι₁ → ℝ → κ → ℂ}
--       {Λ₂ : ι₂ → ℝ → κ → ℂ} (hΛ₁ : ∀ j c, Continuous fun t ↦ Λ₁ j t c)
--       (hΛ₂ : ∀ j c, Continuous fun t ↦ Λ₂ j t c) {β₁ : ι₁ → ℝ → ℂ} {β₂ : ι₂ → ℝ → ℂ}
--       (h₁ : BetaOK β₁) (h₂ : BetaOK β₂) :
--       bilForm J₁ J₂ (fun j₁ t₁ j₂ t₂ ↦ ∑ c ∈ P, f c * (conj (Λ₁ j₁ t₁ c) * Λ₂ j₂ t₂ c)) β₁ β₂ =
--         ∑ c ∈ P, f c * (conj (sideSum J₁ β₁ Λ₁ c) * sideSum J₂ β₂ Λ₂ c)
--   ```
--
--   It is used in the proofs of `Young.Hybrid.bilBound_base`, `Young.Hybrid.bilForm_base_prime`, `Young.Hybrid.wsum_eq_bilForm`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `BilCalc`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/BilCalc.lean#L259-L304

import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}
variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}

theorem Young.Hybrid.bilForm_base {κ : Type*} (P : Finset κ) (f : κ → ℂ) {Λ₁ : ι₁ → ℝ → κ → ℂ}
    {Λ₂ : ι₂ → ℝ → κ → ℂ} (hΛ₁ : ∀ j c, Continuous fun t ↦ Λ₁ j t c)
    (hΛ₂ : ∀ j c, Continuous fun t ↦ Λ₂ j t c) {β₁ : ι₁ → ℝ → ℂ} {β₂ : ι₂ → ℝ → ℂ}
    (h₁ : BetaOK β₁) (h₂ : BetaOK β₂) :
    bilForm J₁ J₂ (fun j₁ t₁ j₂ t₂ ↦ ∑ c ∈ P, f c * (conj (Λ₁ j₁ t₁ c) * Λ₂ j₂ t₂ c)) β₁ β₂ =
      ∑ c ∈ P, f c * (conj (sideSum J₁ β₁ Λ₁ c) * sideSum J₂ β₂ Λ₂ c) := by sorry
