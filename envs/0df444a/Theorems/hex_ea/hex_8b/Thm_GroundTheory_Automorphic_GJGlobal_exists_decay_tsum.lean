-- Prove2me | Theorems.hex_ea.hex_8b.Thm_GroundTheory_Automorphic_GJGlobal_exists_decay_tsum
-- name    : GroundTheory.Automorphic.GJGlobal.exists_decay_tsum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:19:29.001799+00:00
-- url     : https://prove2.me/theorems/ea8b67b5-0959-537a-9d18-07a4fab36cde
-- title:
--   GJGlobal: exists decay tsum
-- statement:
--   The GJGlobal construction uses the exists decay tsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L460-L515
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L460-L515

import Mathlib
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.exists_decay_tsum (hn : 0 < n) {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ}
    (hΦ : Φ ∈ matrixSchwartzBruhat K n) {ψ₁ ψ₂ : AdelicGLn.AdelicGL K n → ℂ}
    (h₁ : ψ₁ ∈ AutomorphicForm.cuspForms K n) (h₂ : ψ₂ ∈ AutomorphicForm.cuspForms K n) (N : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Reduction.normOneGL K n, ∀ y ∈ Reduction.normOneGL K n,
      ∀ t : {r : ℝ // 0 < r}, 1 ≤ (t : ℝ) →
      Summable (fun γ : GL (Fin n) K => ‖Φ ((Reduction.centralSection K n t * x⁻¹ *
        AdelicGLn.diagonal K n γ * y : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K])‖) ∧
      ‖ψ₂ x‖ * ‖ψ₁ y‖ * ∑' γ : GL (Fin n) K, ‖Φ ((Reduction.centralSection K n t * x⁻¹ *
        AdelicGLn.diagonal K n γ * y : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K])‖ ≤
        C * (t : ℝ) ^ (-N) := by sorry
