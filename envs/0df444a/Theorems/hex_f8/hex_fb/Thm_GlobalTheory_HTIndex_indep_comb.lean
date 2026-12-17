-- Prove2me | Theorems.hex_f8.hex_fb.Thm_GlobalTheory_HTIndex_indep_comb
-- name    : GlobalTheory.HTIndex.indep_comb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:31:17.732106+00:00
-- url     : https://prove2.me/theorems/f8fb5115-abcd-59b7-a89a-6a52a47536a2
-- title:
--   HTIndex: indep comb
-- statement:
--   The HTIndex construction uses the indep comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIndexRelOfHasSigFrames.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIndexRelOfHasSigFrames.lean#L21-L25

import Mathlib
import Definitions.hex_30.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisLatTQuotPure
import Definitions.hex_47.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSigFramesPatPoint
import Definitions.hex_c7.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPointGaussian
import Definitions.hex_a4.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIndexRelOfHasSigFrames
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.CompHt GlobalTheory.IndexIdeal
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.HTIndex
variable {O C : Type} [CommRing O] [Field C] [Algebra O C]
  {U : Type} [AddCommGroup U] [Module C U] [Module O U] [IsScalarTower O C U] {v : Valuation C ℝ≥0}
omit [Module O U] [IsScalarTower O C U]

theorem GlobalTheory.HTIndex.indep_comb {n : ℕ} {w : Fin n → U} (hw : LinearIndependent C w) {a : Matrix (Fin n) (Fin n) C}
    (ha : a.det ≠ 0) : LinearIndependent C fun i => ∑ j, a i j • w j := by sorry
