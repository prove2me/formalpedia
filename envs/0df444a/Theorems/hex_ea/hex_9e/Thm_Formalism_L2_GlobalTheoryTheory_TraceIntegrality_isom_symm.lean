-- Prove2me | Theorems.hex_ea.hex_9e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_isom_symm
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.isom_symm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:54:06.975364+00:00
-- url     : https://prove2.me/theorems/ea9e4512-7eab-5fd9-976d-243579e87aea
-- title:
--   Trace Integrality: isom symm
-- statement:
--   The Trace Integrality construction uses the isom symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsFrame.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsFrame.lean#L31-L34

import Definitions.hex_b0.hex_f6.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLinks
import Definitions.hex_bb.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.isom_symm (S : HSpace E) (γ : S.V ≃ₗ[E] S.V) (hγ : ∀ x y, S.hT (γ x) (γ y) = S.hT x y) :
    ∀ x y, S.hT (γ.symm x) (γ.symm y) = S.hT x y := by sorry
