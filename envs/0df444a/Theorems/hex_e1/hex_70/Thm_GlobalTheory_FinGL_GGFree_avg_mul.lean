-- Prove2me | Theorems.hex_e1.hex_70.Thm_GlobalTheory_FinGL_GGFree_avg_mul
-- name    : GlobalTheory.FinGL.GGFree.avg_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:13:37.040318+00:00
-- url     : https://prove2.me/theorems/e1708ff9-4b9a-5298-a93f-9b691964fa0a
-- title:
--   GGFree: avg mul
-- statement:
--   The GGFree construction uses the avg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerSpaceDimFiniteGLLeOne.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerSpaceDimFiniteGLLeOne.lean#L52-L59

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.GGFree
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (τ : Representation ℂ G V) (U : Subgroup G) [Fintype U] (χ : G → ℂ)

theorem GlobalTheory.FinGL.GGFree.avg_mul (hmul : ∀ u ∈ U, ∀ u' ∈ U, χ (u * u') = χ u * χ u') (a : G) (ha : a ∈ U) :
    avg τ U χ * τ a = χ a • avg τ U χ := by sorry
