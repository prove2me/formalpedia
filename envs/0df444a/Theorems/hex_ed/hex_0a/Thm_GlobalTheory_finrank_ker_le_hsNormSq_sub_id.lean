-- Prove2me | Theorems.hex_ed.hex_0a.Thm_GlobalTheory_finrank_ker_le_hsNormSq_sub_id
-- name    : GlobalTheory.finrank_ker_le_hsNormSq_sub_id
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:34:52.066965+00:00
-- url     : https://prove2.me/theorems/ed0a2942-1979-5bd2-ba05-c86e7012fbda
-- title:
--   Global Theory: finrank ker le hs Norm Sq sub id
-- statement:
--   The Global Theory construction uses the finrank ker le hs Norm Sq sub id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FinrankKerLeHilbertSchmidtNormSqSubId.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FinrankKerLeHilbertSchmidtNormSqSubId.lean#L9-L25

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumNormSqOrthonormalLeHilbertSchmidtStatement
import Definitions.hex_7d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinrankKerLeHilbertSchmidtNormSqSubId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S
open scoped InnerProductSpace
open GlobalTheory

theorem GlobalTheory.finrank_ker_le_hsNormSq_sub_id {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (K : V →L[ℂ] V) (N : Submodule ℂ V) (hN : ∀ x ∈ N, K x = 0) :
    (Module.finrank ℂ N : ℝ) ≤ hsNormSq (K - ContinuousLinearMap.id ℂ V) := by sorry
