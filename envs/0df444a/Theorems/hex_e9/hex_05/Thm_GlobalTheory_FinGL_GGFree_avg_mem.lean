-- Prove2me | Theorems.hex_e9.hex_05.Thm_GlobalTheory_FinGL_GGFree_avg_mem
-- name    : GlobalTheory.FinGL.GGFree.avg_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:13:35.420457+00:00
-- url     : https://prove2.me/theorems/e905868e-dd69-5100-8576-3edcb4f61cad
-- title:
--   GGFree: avg mem
-- statement:
--   The GGFree construction uses the avg mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerSpaceDimFiniteGLLeOne.lean#L70-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerSpaceDimFiniteGLLeOne.lean#L70-L74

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

theorem GlobalTheory.FinGL.GGFree.avg_mem (hmul : ∀ u ∈ U, ∀ u' ∈ U, χ (u * u') = χ u * χ u') (v : V) :
    avg τ U χ v ∈ eig τ U χ := by sorry
