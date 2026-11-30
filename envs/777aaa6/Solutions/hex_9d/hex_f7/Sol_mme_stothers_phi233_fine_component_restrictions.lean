-- Prove2me | solution 1 for mme_stothers_phi233_fine_component_restrictions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-09-02T20:47:37.306922+00:00
-- url     : https://prove2.me/submissions/e8943976-bd03-471b-a8b6-5244c2f700eb

import Definitions.hex_62.hex_0b.Def_mme_stothers_phi116_fine_blocks
import Definitions.hex_d7.hex_35.Def_mme_tensor_bridge
import Theorems.hex_8e.hex_85.Thm_mme_CW_fourth_fine_block_restrict_of_factors
import Theorems.hex_9e.hex_75.Thm_mme_CW_square_canonical_elementary_blocks
import Theorems.hex_48.hex_5c.Thm_mme_CW_square_canonical_coupled112_restrict
import Theorems.hex_ff.hex_07.Thm_mme_CW_square_canonical_coupled121_restrict
import Theorems.hex_cc.hex_c4.Thm_mme_CW_square_canonical_coupled211_restrict

open MME

universe u

set_option autoImplicit false

theorem solution
    {K : Type u} [Field K] (q : ℕ) :
    TensorObj.Restrict (MMObj K 1 (q ^ 2 + 2) (2 * q))
      (MME.StothersFourth.Phi116.cwFourthFineBlockObj K q 0 1 3 2 2 0) ∧
    TensorObj.Restrict
      (TensorObj.kron (MMObj K 1 1 (q ^ 2 + 2))
        (TensorObj.permObj cyclicPerm (coupledObj K q)))
      (MME.StothersFourth.Phi116.cwFourthFineBlockObj K q 0 2 2 2 1 1) ∧
    TensorObj.Restrict (MMObj K (q ^ 2 + 2) 1 (2 * q))
      (MME.StothersFourth.Phi116.cwFourthFineBlockObj K q 0 3 1 2 0 2) ∧
    TensorObj.Restrict (MMObj K (2 * q) (2 * q) 1)
      (MME.StothersFourth.Phi116.cwFourthFineBlockObj K q 1 0 3 1 3 0) ∧
    TensorObj.Restrict
      (TensorObj.kron (coupledObj K q)
        (TensorObj.permObj (cyclicPerm.trans cyclicPerm) (coupledObj K q)))
      (MME.StothersFourth.Phi116.cwFourthFineBlockObj K q 1 1 2 1 2 1) ∧
    TensorObj.Restrict
      (TensorObj.kron
        (TensorObj.permObj (cyclicPerm.trans cyclicPerm) (coupledObj K q))
        (coupledObj K q))
      (MME.StothersFourth.Phi116.cwFourthFineBlockObj K q 1 2 1 1 1 2) ∧
    TensorObj.Restrict (MMObj K (2 * q) (2 * q) 1)
      (MME.StothersFourth.Phi116.cwFourthFineBlockObj K q 1 3 0 1 0 3) ∧
    TensorObj.Restrict (MMObj K (q ^ 2 + 2) 1 (2 * q))
      (MME.StothersFourth.Phi116.cwFourthFineBlockObj K q 2 0 2 0 3 1) ∧
    TensorObj.Restrict
      (TensorObj.kron
        (TensorObj.permObj cyclicPerm (coupledObj K q))
        (MMObj K 1 1 (q ^ 2 + 2)))
      (MME.StothersFourth.Phi116.cwFourthFineBlockObj K q 2 1 1 0 2 2) ∧
    TensorObj.Restrict (MMObj K 1 (q ^ 2 + 2) (2 * q))
      (MME.StothersFourth.Phi116.cwFourthFineBlockObj K q 2 2 0 0 1 3) := by
  obtain ⟨_, _, _, _, h013, h031, h103, _, h130, _, h022, h202, h220⟩ :=
    mme_CW_square_canonical_elementary_blocks (K := K) q
  have h112 := mme_CW_square_canonical_coupled112_restrict (K := K) q
  have h121 := mme_CW_square_canonical_coupled121_restrict (K := K) q
  have h211 := mme_CW_square_canonical_coupled211_restrict (K := K) q
  constructor
  · have hp := mme_CW_fourth_fine_block_restrict_of_factors q 0 1 3 2 2 0 h013 h220
    exact TensorObj.Restrict.trans
      (by simpa using
        (MMObj_kron_iso (K := K) 1 1 (2 * q) 1 (q ^ 2 + 2) 1).2) hp
  constructor
  · exact mme_CW_fourth_fine_block_restrict_of_factors q 0 2 2 2 1 1 h022 h211
  constructor
  · have hp := mme_CW_fourth_fine_block_restrict_of_factors q 0 3 1 2 0 2 h031 h202
    exact TensorObj.Restrict.trans
      (by simpa using
        (MMObj_kron_iso (K := K) 1 1 (2 * q) (q ^ 2 + 2) 1 1).2) hp
  constructor
  · have hp := mme_CW_fourth_fine_block_restrict_of_factors q 1 0 3 1 3 0 h103 h130
    exact TensorObj.Restrict.trans
      (by simpa using
        (MMObj_kron_iso (K := K) (2 * q) 1 1 1 (2 * q) 1).2) hp
  constructor
  · exact mme_CW_fourth_fine_block_restrict_of_factors q 1 1 2 1 2 1 h112 h121
  constructor
  · exact mme_CW_fourth_fine_block_restrict_of_factors q 1 2 1 1 1 2 h121 h112
  constructor
  · have hp := mme_CW_fourth_fine_block_restrict_of_factors q 1 3 0 1 0 3 h130 h103
    exact TensorObj.Restrict.trans
      (by simpa using
        (MMObj_kron_iso (K := K) 1 (2 * q) 1 (2 * q) 1 1).2) hp
  constructor
  · have hp := mme_CW_fourth_fine_block_restrict_of_factors q 2 0 2 0 3 1 h202 h031
    exact TensorObj.Restrict.trans
      (by simpa using
        (MMObj_kron_iso (K := K) (q ^ 2 + 2) 1 1 1 1 (2 * q)).2) hp
  constructor
  · exact mme_CW_fourth_fine_block_restrict_of_factors q 2 1 1 0 2 2 h211 h022
  · have hp := mme_CW_fourth_fine_block_restrict_of_factors q 2 2 0 0 1 3 h220 h013
    exact TensorObj.Restrict.trans
      (by simpa using
        (MMObj_kron_iso (K := K) 1 (q ^ 2 + 2) 1 1 1 (2 * q)).2) hp
