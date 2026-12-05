-- Prove2me | Theorems.hex_fd.hex_f5.Thm_GlobalTheory_TypeSum_CasBasis_pList_mem_lieSet
-- name    : GlobalTheory.TypeSum.CasBasis.pList_mem_lieSet
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:50:24.566329+00:00
-- url     : https://prove2.me/theorems/fdf591f5-769f-5cb2-8c31-e69cf2512dc8
-- title:
--   Cas Basis: p List mem lie Set
-- statement:
--   The Cas Basis construction uses the p List mem lie Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OrthonormalBasesMemUnitaryLieAlgebra.lean#L73-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OrthonormalBasesMemUnitaryLieAlgebra.lean#L73-L81

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_55.hex_38.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthonormalBasesMemUnitaryLieAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.TypeSum.CasBasis.pList_mem_lieSet {X : Mx n} (hX : X ∈ pList ε) : X ∈ lieSet ε := by sorry
