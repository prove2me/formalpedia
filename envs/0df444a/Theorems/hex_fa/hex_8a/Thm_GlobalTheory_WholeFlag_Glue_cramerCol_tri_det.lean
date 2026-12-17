-- Prove2me | Theorems.hex_fa.hex_8a.Thm_GlobalTheory_WholeFlag_Glue_cramerCol_tri_det
-- name    : GlobalTheory.WholeFlag.Glue.cramerCol_tri_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:52:53.691616+00:00
-- url     : https://prove2.me/theorems/fa8a1fe9-bb87-5dc3-9432-48fb557c61ed
-- title:
--   Glue: cramer Col tri det
-- statement:
--   The Glue construction uses the cramer Col tri det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CramerTriBlockTriangular.lean#L107-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CramerTriBlockTriangular.lean#L107-L127

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_84.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CramerTriBlockTriangular
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
open scoped Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue

theorem GlobalTheory.WholeFlag.Glue.cramerCol_tri_det :
    ∀ {K : Type} [Field K] {g : ℕ} (H : Matrix (Fin (g + g)) (Fin g) K) (σ : ∀ k : ℕ, Fin k → Fin (g + g)),
      (∀ (k : ℕ) (hk : k ≤ g), minorAt H k hk (σ k) ≠ 0) → ∃ B : Matrix (Fin g) (Fin g) K, B.BlockTriangular id ∧
        (∀ k : Fin g, B k k = minorAt H k k.2.le (σ k) / minorAt H ((k : ℕ) + 1) k.2 (σ ((k : ℕ) + 1))) ∧
        cramerCol H σ = H * B ∧ (rowSel (σ g) * cramerCol H σ).det = 1 := by sorry
