-- Prove2me | Theorems.hex_ef.hex_c8.Thm_GroundTheory_Automorphic_CuspidalSpectrum_norm_infAt_conj_le
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.norm_infAt_conj_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:12:53.383185+00:00
-- url     : https://prove2.me/theorems/efc867b9-3507-5c9f-9923-c2073993e595
-- title:
--   Cuspidal Spectrum: norm inf At conj le
-- statement:
--   The Cuspidal Spectrum construction uses the norm inf At conj le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelCount.lean#L90-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelCount.lean#L90-L146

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.norm_infAt_conj_le (w : InfinitePlace K) (b q : AdelicGLn.AdelicGL K n) (ρ : Fin n → ℝ)
    (hρ : ∀ i, 0 < ρ i) {β₁ β₂ β₃ L : ℝ}
    (h1 : ∀ i j, ‖(infAt w b : Matrix (Fin n) (Fin n) w.Completion) i j‖ ≤ β₁)
    (h2 : ∀ i j, ‖(infAt w q : Matrix (Fin n) (Fin n) w.Completion) i j‖ ≤ β₂)
    (h3 : ∀ i j, ‖(((infAt w b)⁻¹ : GL (Fin n) w.Completion) : Matrix (Fin n) (Fin n) w.Completion)
      i j‖ ≤ β₃)
    (hL : ∀ l m, ρ l / ρ m ≤ L) (hβ₁ : 0 ≤ β₁) (i j : Fin n) :
    ‖(infAt w (b * diagUnits n (fun i => posIdele (K := K) (ρ i) (hρ i)) * q *
      (diagUnits n (fun i => posIdele (K := K) (ρ i) (hρ i)))⁻¹ * b⁻¹) :
        Matrix (Fin n) (Fin n) w.Completion) i j‖ ≤ (n : ℝ) ^ 2 * (β₁ * (L * β₂) * β₃) := by sorry
