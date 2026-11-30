-- Prove2me | Theorems.hex_e4.hex_a3.Thm_GlobalTheory_DetInv_span_top_of_residue_span_top
-- name    : GlobalTheory.DetInv.span_top_of_residue_span_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:56:35.837996+00:00
-- url     : https://prove2.me/theorems/e4a33ff7-3062-5e2a-a88d-a61c3d123967
-- title:
--   Det Inv: span top of residue span top
-- statement:
--   The Det Inv construction uses the span top of residue span top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanTopOfResidueSpanTop.lean#L8-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanTopOfResidueSpanTop.lean#L8-L57

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_47.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanTopOfResidueSpanTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv

theorem GlobalTheory.DetInv.span_top_of_residue_span_top :
    ∀ (A k ι : Type) [CommRing A] [IsLocalRing A] [Field k] [Fintype ι] (h : ℕ) (c : A →+* k)
      (g : ι → Fin h → A), Function.Surjective c →
      Submodule.span k (Set.range fun i => fun j => c (g i j)) = ⊤ →
      Submodule.span A (Set.range g) = ⊤ := by sorry
