-- Prove2me | Theorems.hex_f2.hex_b8.Thm_GlobalTheory_CovolIndep_isFundamentalDomain_of_ae_eq
-- name    : GlobalTheory.CovolIndep.isFundamentalDomain_of_ae_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:53:07.710026+00:00
-- url     : https://prove2.me/theorems/f2b8a49f-3233-4d2e-83f7-3c3f8917d5db
-- title:
--   Covol Indep: is Fundamental Domain of ae eq
-- statement:
--   The Covol Indep construction uses the is Fundamental Domain of ae eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AeMeasureSetOfSmulMemEqZero.lean#L7-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AeMeasureSetOfSmulMemEqZero.lean#L7-L23

import Mathlib
import Definitions.hex_ea.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AeMeasureSetOfSmulMemEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CovolIndep

theorem GlobalTheory.CovolIndep.isFundamentalDomain_of_ae_eq {Γ X : Type} [Group Γ] [Countable Γ] [MeasurableSpace X]
    [MulAction Γ X] [MeasurableConstSMul Γ X] {μ : Measure X} [SMulInvariantMeasure Γ X μ]
    {s t : Set X} (h : IsFundamentalDomain Γ s μ) (hst : t =ᵐ[μ] s) :
    IsFundamentalDomain Γ t μ := by sorry
