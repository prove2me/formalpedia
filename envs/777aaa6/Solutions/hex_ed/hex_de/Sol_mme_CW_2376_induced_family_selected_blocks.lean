-- Prove2me | solution 1 for mme_CW_2376_induced_family_selected_blocks
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-08-24T17:33:54.783451+00:00
-- url     : https://prove2.me/submissions/cd8a0400-acf5-4806-86b3-a8428b6b13bb

import Theorems.hex_a1.hex_ed.Thm_mme_CW_2376_induced_family_address_block_zeroing
import Theorems.hex_3f.hex_ae.Thm_mme_CW_2376_exact_address_block_restrict_profile_core

open MME

set_option autoImplicit false

universe u

theorem solution
    {K : Type u} [Field K]
    (cert : CWSquareFiveGradeCertificate K 6)
    (m : ℕ) (F : Finset (CW2376ExactProfileAddress m))
    (hF : CW2376InducedModeDisjoint F) :
    ∃ B : Fin F.card → TensorObj K 3,
      TensorObj.Restrict (TensorObj.bigAdd B)
        ((TensorObj.kron (CWObj K 6) (CWObj K 6)).kronPow
          (cw2376ProfileLength m)) ∧
      ∀ j, TensorObj.Restrict (cw2376ProfileCore K m) (B j) := by
  obtain ⟨e, hzero⟩ :=
    mme_CW_2376_induced_family_address_block_zeroing cert m F hF
  refine ⟨fun j => cw2376ExactAddressBlock cert (e j).1,
    hzero, ?_⟩
  intro j
  exact mme_CW_2376_exact_address_block_restrict_profile_core
    cert m (e j).1
