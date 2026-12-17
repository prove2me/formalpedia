-- Prove2me | Theorems.hex_f0.hex_6c.Thm_GlobalTheory_T_exists_permutation_leading_minors
-- name    : GlobalTheory.T.exists_permutation_leading_minors
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:59:56.514421+00:00
-- url     : https://prove2.me/theorems/f06c4920-61ea-5652-821e-f478c98c668e
-- title:
--   T: exists permutation leading minors
-- statement:
--   The T construction uses the exists permutation leading minors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPermutationLeadingMinorsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPermutationLeadingMinorsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermutationLeadingMinors
import Mathlib
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellOpenLe
import Definitions.hex_2f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermutationLeadingMinorsStatement
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_permutation_leading_minors : ∀ {R : Type} [CommRing R] [IsLocalRing R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R), IsUnit M.det → ∃ w : Equiv.Perm (Fin m), ∀ (k : ℕ) (hk : k ≤ m), IsUnit ((M.submatrix id w).submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by sorry
