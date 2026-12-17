-- Prove2me | Theorems.hex_ee.hex_ef.Thm_Young_Hybrid_bilBound_tsum
-- name    : Young.Hybrid.bilBound_tsum
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:03.613093+00:00
-- url     : https://prove2.me/theorems/eeef7a6c-8b39-52be-ad36-85024f67dfb0
-- title:
--   Sum layer
-- statement:
--   **Sum layer**: a kernel $K = Σ'_d K_d$ with $BilBound (K_d) (B d)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `BilCalc`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/BilCalc.lean#L455-L532

import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}
variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}

theorem Young.Hybrid.bilBound_tsum {α : Type*} [Countable α] (Kd : α → ι₁ → ℝ → ι₂ → ℝ → ℂ)
    {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} (hK : ∀ j₁ t₁ j₂ t₂, K j₁ t₁ j₂ t₂ = ∑' d, Kd d j₁ t₁ j₂ t₂)
    (hc : ∀ d, KCont (Kd d)) {G : α → ℝ} (hG : Summable G)
    (hb : ∀ d j₁ t₁ j₂ t₂, ‖Kd d j₁ t₁ j₂ t₂‖ ≤ G d) {B : α → ℝ} (hB : Summable B)
    (h : ∀ d, BilBound J₁ J₂ S₁ S₂ (Kd d) (B d)) : BilBound J₁ J₂ S₁ S₂ K (∑' d, B d) := by sorry
