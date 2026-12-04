-- Prove2me | Theorems.hex_f3.hex_17.Thm_GroundTheory_Automorphic_Parabolic_not_surjective_of_blockEmb
-- name    : GroundTheory.Automorphic.Parabolic.not_surjective_of_blockEmb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:24:09.547352+00:00
-- url     : https://prove2.me/theorems/f3172c9a-900c-5a1a-a590-72763d24b0b7
-- title:
--   Parabolic: not surjective of block Emb
-- statement:
--   The Parabolic construction uses the not surjective of block Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L349-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L349-L396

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
universe u

theorem GroundTheory.Automorphic.Parabolic.not_surjective_of_blockEmb {δ : Fin n → ℕ} {X : Type*} [AddCommGroup X] [Module ℂ X]
    {U : Type u} [AddCommGroup U] [Module ℂ U] {P : Representation ℂ (levi F n δ) X}
    (hP : IsSmooth P) {a : Set.range δ} {ε : Fin (blockSize δ a) → ℕ} (hε : ∃ k l, ε k ≠ ε l)
    (hcent : ∀ z ∈ Subgroup.center (GL (Fin (blockSize δ a)) F), ∃ c : ℂ, ∀ f,
      P (blockEmb F δ a z) f = c • f)
    (hzero : ∀ (V₀ : Type u) [AddCommGroup V₀] [Module ℂ V₀]
      (π₀ : Representation ℂ (GL (Fin (blockSize δ a)) F) V₀),
      Subsingleton (JacquetModule F (blockSize δ a) ε π₀) →
        ∀ φ : Representation.IntertwiningMap π₀ (P.comp (blockEmb F δ a)), φ = 0)
    {τ : Representation ℂ (levi F n δ) U} [τ.IsIrreducible] (hτ : IsSmooth τ)
    (hτc : IsCuspidal τ) (C : Subrepresentation P)
    (p : Representation.IntertwiningMap C.toRepresentation τ) : ¬ Function.Surjective p := by sorry
