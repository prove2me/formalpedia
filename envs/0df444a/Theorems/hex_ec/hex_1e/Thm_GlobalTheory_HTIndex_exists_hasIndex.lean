-- Prove2me | Theorems.hex_ec.hex_1e.Thm_GlobalTheory_HTIndex_exists_hasIndex
-- name    : GlobalTheory.HTIndex.exists_hasIndex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:47:51.857688+00:00
-- url     : https://prove2.me/theorems/ec1ed0ab-8fb5-5593-8c82-c72496985d39
-- title:
--   HTIndex: exists has Index
-- statement:
--   The HTIndex construction uses the exists has Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIndexRelOfHasSigFrames.lean#L44-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIndexRelOfHasSigFrames.lean#L44-L53

import Mathlib
import Definitions.hex_30.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisLatTQuotPure
import Definitions.hex_47.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSigFramesPatPoint
import Definitions.hex_c7.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPointGaussian
import Definitions.hex_a4.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIndexRelOfHasSigFrames
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.HTIndex.exists_hasIndex {n : ℕ} {w x : Fin n → U} (hw : LinearIndependent C w) {a : Matrix (Fin n) (Fin n) C}
    (ha : a.det ≠ 0) (hx : ∀ i, x i = ∑ j, a i j • w j) (hm : ∀ i, x i ∈ Submodule.span O (Set.range w)) :
    ∃ d : O, algebraMap O C d = a.det ∧
      HasIndex C n (Submodule.span O (Set.range w)) (Submodule.span O (Set.range x)) (Ideal.span {d}) := by sorry
