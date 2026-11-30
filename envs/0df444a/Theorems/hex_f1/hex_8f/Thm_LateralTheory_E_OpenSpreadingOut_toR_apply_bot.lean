-- Prove2me | Theorems.hex_f1.hex_8f.Thm_LateralTheory_E_OpenSpreadingOut_toR_apply_bot
-- name    : LateralTheory.E.OpenSpreadingOut.toR_apply_bot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:13:52.528117+00:00
-- url     : https://prove2.me/theorems/f18f40f8-c72f-5eea-ae1d-b3044a015c90
-- title:
--   Open Spreading Out: to R apply bot
-- statement:
--   The Open Spreading Out construction uses the to R apply bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OpenSpreadingOut.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OpenSpreadingOut.lean#L9-L14

import Definitions.hex_2d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutLocallyQuasiFinite
import Definitions.hex_ab.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroForallComplexPointExtend
import Definitions.hex_ff.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_OpenSpreadingOut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut Topology
open LateralTheory LateralTheory.E LateralTheory.E.OpenSpreadingOut

theorem LateralTheory.E.OpenSpreadingOut.toR_apply_bot {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (R : Subalgebra k Ω) :
    (toR R) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Ω) =
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) := by sorry
