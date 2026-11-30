-- Prove2me | Theorems.hex_f7.hex_ba.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_add
-- name    : GroundTheory.Automorphic.GodementJacquet.RatFE.add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:30:02.242264+00:00
-- url     : https://prove2.me/theorems/f7ba2e95-b3d1-4f1c-82f7-caa927fc0279
-- title:
--   Rat FE: add
-- statement:
--   The Rat FE construction uses the add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFERat.lean#L118-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFERat.lean#L118-L139

import Mathlib
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
import Definitions.hex_38.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GJFERat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Polynomial
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
open GroundTheory.Automorphic.GodementJacquet.RatFE
variable {γ γ' γ₁ γ₂ : RatFunc ℂ} {a b a₁ a₂ b₁ b₂ : ℂ → ℂ}

theorem GroundTheory.Automorphic.GodementJacquet.RatFE.add (h₁ : RatFE F γ a₁ b₁) (h₂ : RatFE F γ a₂ b₂) :
    RatFE F γ (fun s => a₁ s + a₂ s) (fun s => b₁ s + b₂ s) := by sorry
