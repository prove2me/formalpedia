-- Prove2me | Theorems.hex_eb.hex_ae.Thm_GroundTheory_Automorphic_GL2Classical_diagonal_mul_realEmb_mul_finEmb
-- name    : GroundTheory.Automorphic.GL2Classical.diagonal_mul_realEmb_mul_finEmb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:03:21.907735+00:00
-- url     : https://prove2.me/theorems/ebae907a-92f4-5ece-838f-3155a37a826c
-- title:
--   GL2 Classical: diagonal mul real Emb mul fin Emb
-- statement:
--   The GL2 Classical construction uses the diagonal mul real Emb mul fin Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Adelic.lean#L82-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Adelic.lean#L82-L90

import Mathlib
import Definitions.hex_43.hex_5c.Def_GroundTheory_AutomorphicForms_GL2Classical_ExistsIntOfMemIntegralFiniteAdeles
import Definitions.hex_3c.hex_cc.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Archimedean
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix CongruenceSubgroup
open GroundTheory.Global
open scoped MatrixGroups
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ

theorem GroundTheory.Automorphic.GL2Classical.diagonal_mul_realEmb_mul_finEmb (δ γ : GL (Fin 2) ℚ) (h : GL (Fin 2) ℝ)
    (u : FiniteAdelicGL ℚ 2) :
    diagonal ℚ 2 δ * realEmb h * finEmb ℚ 2 u =
      diagonal ℚ 2 (δ * γ) * realEmb ((toReal γ)⁻¹ * h) *
        finEmb ℚ 2 ((finiteDiagonal ℚ 2 γ)⁻¹ * u) := by sorry
