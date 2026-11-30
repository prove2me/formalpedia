-- Prove2me | Theorems.hex_ef.hex_34.Thm_GroundTheory_Automorphic_GodementJacquet_exists_eval_mul
-- name    : GroundTheory.Automorphic.GodementJacquet.exists_eval_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:16:56.274942+00:00
-- url     : https://prove2.me/theorems/ef342cba-f52c-5a47-8a4b-4c00da2618bc
-- title:
--   Godement Jacquet: exists eval mul
-- statement:
--   The Godement Jacquet construction uses the exists eval mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalZeta.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalZeta.lean#L39-L46

import Mathlib
import Definitions.hex_db.hex_ae.Def_GroundTheory_AutomorphicForms_GL2_GJLaurentIdeal
import Definitions.hex_34.hex_fb.Def_GroundTheory_AutomorphicForms_GL2_GJZetaCore
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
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
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Polynomial
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem GroundTheory.Automorphic.GodementJacquet.exists_eval_mul (R₁ R₂ : RatFunc ℂ) :
    ∃ ε > 0, ∀ x : ℂ, x ≠ 0 → ‖x‖ < ε →
      (R₁ * R₂).eval (RingHom.id ℂ) x = R₁.eval (RingHom.id ℂ) x * R₂.eval (RingHom.id ℂ) x := by sorry
