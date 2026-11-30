-- Prove2me | Theorems.hex_eb.hex_59.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_encard_le_siegel
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.exists_encard_le_siegel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:31:34.225521+00:00
-- url     : https://prove2.me/theorems/eb597a79-30db-5619-8eb4-a7cd35274336
-- title:
--   Cuspidal Spectrum: exists encard le siegel
-- statement:
--   The Cuspidal Spectrum construction uses the exists encard le siegel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelCount.lean#L148-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelCount.lean#L148-L266

import Mathlib
import Definitions.hex_bb.hex_94.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Counting
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_a3.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Set Matrix
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.exists_encard_le_siegel {ω : Set (AdelicGLn.AdelicGL K n)} (hω : IsCompact ω) {t : ℝ}
    (ht : 0 < t) {Q : Set (normOneGL K n)} (hQ : IsCompact Q) :
    ∃ (C : ℝ) (N : ℕ), ∀ b ∈ ω, ∀ (ρ : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i),
      (∀ i j : Fin n, (j : ℕ) = i + 1 → t * ρ j ≤ ρ i) →
      ∀ k ∈ (maxCompact : Subgroup (AdelicGLn.AdelicGL K n)), ∀ x : normOneGL K n,
      (x : AdelicGLn.AdelicGL K n) = b * diagUnits n (fun i => posIdele (K := K) (ρ i) (hρ i)) * k →
      ∀ R : ℝ, 1 ≤ R → (∀ i j : Fin n, i < j → ρ i / ρ j ≤ R) →
      ∃ m : ℕ, (m : ℝ) ≤ C * R ^ N ∧ ∀ z : normOneGL K n,
        {γ : rationalGLOne K n | γ • z ∈ (fun y => x * y) '' Q}.encard ≤ m := by sorry
