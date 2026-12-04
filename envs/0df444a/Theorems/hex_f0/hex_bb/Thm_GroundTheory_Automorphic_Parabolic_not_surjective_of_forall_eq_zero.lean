-- Prove2me | Theorems.hex_f0.hex_bb.Thm_GroundTheory_Automorphic_Parabolic_not_surjective_of_forall_eq_zero
-- name    : GroundTheory.Automorphic.Parabolic.not_surjective_of_forall_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:24:03.995585+00:00
-- url     : https://prove2.me/theorems/f0bb4d9a-362e-5ec7-b28a-d7a55412368a
-- title:
--   Parabolic: not surjective of forall eq zero
-- statement:
--   The Parabolic construction uses the not surjective of forall eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L310-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L310-L331

import Mathlib
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
import Definitions.hex_7e.hex_3a.Def_GroundTheory_AutomorphicForms_FiniteLengthLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {m : ℕ}

theorem GroundTheory.Automorphic.Parabolic.not_surjective_of_forall_eq_zero {U V₀ : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V₀] [Module ℂ V₀] {ρ : Representation ℂ (GL (Fin m) F) U}
    {ω : GL (Fin m) F → ℂ} (hρ : IsSmooth ρ) (hωρ : HasCentralChar ρ ω)
    {π₀ : Representation ℂ (GL (Fin m) F) V₀} [π₀.IsIrreducible] (hπ₀ : IsSmooth π₀)
    (hsc : IsSupercuspidal π₀) (hzero : ∀ φ : Representation.IntertwiningMap π₀ ρ, φ = 0)
    (D : Subrepresentation ρ) (q : Representation.IntertwiningMap D.toRepresentation π₀) :
    ¬ Function.Surjective q := by sorry
