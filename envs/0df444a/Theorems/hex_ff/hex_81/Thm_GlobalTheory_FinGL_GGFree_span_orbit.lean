-- Prove2me | Theorems.hex_ff.hex_81.Thm_GlobalTheory_FinGL_GGFree_span_orbit
-- name    : GlobalTheory.FinGL.GGFree.span_orbit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:13:30.818828+00:00
-- url     : https://prove2.me/theorems/ff8103f2-0891-5822-9645-8fece4afc82c
-- title:
--   GGFree: span orbit
-- statement:
--   The GGFree construction uses the span orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerSpaceDimFiniteGLLeOne.lean#L19-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerSpaceDimFiniteGLLeOne.lean#L19-L36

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

theorem GlobalTheory.FinGL.GGFree.span_orbit (τ : Representation ℂ G V) (hτ : τ.IsIrreducible) (w : V) (hw : w ≠ 0) :
    Submodule.span ℂ (Set.range fun g => τ g w) = ⊤ := by sorry
