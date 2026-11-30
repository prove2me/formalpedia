-- Prove2me | Theorems.hex_f9.hex_aa.Thm_GlobalTheory_trdeg_le_of_closure_range_union_eq_top
-- name    : GlobalTheory.trdeg_le_of_closure_range_union_eq_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:42:39.588576+00:00
-- url     : https://prove2.me/theorems/f9aa779a-443b-4902-8bdb-2307b8b091f3
-- title:
--   Global Theory: trdeg le of closure range union eq top
-- statement:
--   The Global Theory construction uses the trdeg le of closure range union eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrdegCompositumLe.lean#L6-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrdegCompositumLe.lean#L6-L61

import Mathlib
import Definitions.hex_15.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrdegCompositumLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory

theorem GlobalTheory.trdeg_le_of_closure_range_union_eq_top (K₀ K₁ K₂ L : Type) [Field K₀] [Field K₁] [Field K₂]
    [Field L] [Algebra K₀ K₁] [Algebra K₀ K₂] [Algebra K₁ L] (φ : K₂ →+* L)
    (hφ : φ.comp (algebraMap K₀ K₂) = (algebraMap K₁ L).comp (algebraMap K₀ K₁))
    (hcl : Subfield.closure (Set.range (algebraMap K₁ L) ∪ Set.range φ) = ⊤) :
    Algebra.trdeg K₁ L ≤ Algebra.trdeg K₀ K₂ := by sorry
