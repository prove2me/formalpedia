-- Prove2me | solution 1 for mme_complete_split_112_coupled_restricted_family_certificate
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-09-11T21:38:02.895227+00:00
-- url     : https://prove2.me/submissions/59763506-8c06-41b7-a02a-b9d7a0f4da66

-- Explicitly list the complete public dependency closure for server materialization.
-- Argument adapted from marwahaha's public submission 5c6cd215-8772-4364-893b-57545df0aabe.
import Definitions.hex_70.hex_56.Def_CTensorOneHOneCertificate
import Definitions.hex_68.hex_6c.Def_CTensorOneHOneFamilyCertificate
import Definitions.hex_bc.hex_bc.Def_mme_CW_2376_address_block
import Definitions.hex_32.hex_f7.Def_mme_CW_2376_profile_address
import Definitions.hex_78.hex_01.Def_mme_CW_2376_profile_data
import Definitions.hex_7f.hex_b6.Def_mme_CW_auxiliary_RHS
import Definitions.hex_36.hex_ca.Def_mme_CW_auxiliary_RHS_coupled
import Definitions.hex_c0.hex_bc.Def_mme_CW_coupled_value
import Definitions.hex_af.hex_6b.Def_mme_CW_q6_primary_hash_family
import Definitions.hex_a5.hex_e7.Def_mme_CW_square_canonical_grading
import Definitions.hex_76.hex_c0.Def_mme_CW_square_five_grade_certificate
import Definitions.hex_af.hex_48.Def_mme_CW_tensor
import Definitions.hex_cd.hex_37.Def_mme_TypeGrading_kron
import Definitions.hex_d1.hex_fa.Def_mme_block_subtensor
import Definitions.hex_6e.hex_53.Def_mme_block_tensor
import Definitions.hex_12.hex_d8.Def_mme_complete_split_112_address_words
import Definitions.hex_4d.hex_31.Def_mme_complete_split_112_coupled_grading_data
import Definitions.hex_0c.hex_b3.Def_mme_complete_split_profile_projection
import Definitions.hex_3f.hex_8e.Def_mme_coupled_Ctensor_outer_extraction_data
import Definitions.hex_6f.hex_0d.Def_mme_coupled_Ctensor_packaging_data
import Definitions.hex_ea.hex_e9.Def_mme_dwz_q6_canonical_112_router_data
import Definitions.hex_8b.hex_4e.Def_mme_dwz_square_data
import Definitions.hex_a0.hex_a3.Def_mme_flattening
import Definitions.hex_e0.hex_b5.Def_mme_induced_word_zeroing
import Definitions.hex_39.hex_3a.Def_mme_kron_pow_mode_word_basis
import Definitions.hex_30.hex_5e.Def_mme_mmobj_mul
import Definitions.hex_01.hex_7a.Def_mme_modern_entropy_data
import Definitions.hex_1b.hex_f4.Def_mme_more_asymmetry_first_112_profile_data
import Definitions.hex_51.hex_35.Def_mme_omega
import Definitions.hex_ff.hex_09.Def_mme_omega_strassen
import Definitions.hex_de.hex_29.Def_mme_rank_bridge
import Definitions.hex_b4.hex_a0.Def_mme_stothers_fourth_data
import Definitions.hex_6d.hex_21.Def_mme_strassen_preorder
import Definitions.hex_a4.hex_db.Def_mme_tau_value
import Definitions.hex_e6.hex_90.Def_mme_tensor
import Definitions.hex_9b.hex_54.Def_mme_tensor_quotient
import Definitions.hex_ed.hex_a9.Def_mme_tensor_rank
import Definitions.hex_d3.hex_56.Def_mme_tensor_type_grading
import Theorems.hex_85.hex_d6.Thm_mme_complete_split_112_concrete_four_block_certificate
import Theorems.hex_cc.hex_ae.Thm_mme_complete_split_112_coupled_basis_label_certificate
import Theorems.hex_aa.hex_4d.Thm_mme_complete_split_112_disallowed_word_mismatches_exact_address
import Theorems.hex_76.hex_8c.Thm_mme_complete_split_112_exact_address_histogram
import Theorems.hex_86.hex_11.Thm_mme_complete_split_primary_hash_family_restricted_Ctensor_certificate

set_option autoImplicit false
set_option warningAsError true

open MME MME.CompleteSplit MME.CompleteSplit112 MME.DWZComponentRestriction
open CoupledCTensorPackaging
open scoped NNReal

universe u

theorem solution
    {K : Type u} [Field K] (q : ℕ) {N L G A H : ℕ}
    (p : ℚ) (hLG : L + G = N) (hLp : (L : ℚ) = (2 * N : ℕ) * p)
    (family : CWQ6PrimaryHashFamily N L G A H)
    (beta : Fin 3 → Profile 2)
    (hbeta : ∀ mode sigma,
      (beta mode).probability sigma = (profileProbability p mode sigma : ℝ))
    (epsilon : ℝ≥0) :
    Nonempty
      (CTensorOneHOneFamilyCertificate
        (restrictedPower (coupledObj K q) (liftedCoordBasis K q)
          (fun mode ↦ fineWord mode ∘ liftedCoordGrade q mode)
          beta epsilon (2 * N))
        A H (q ^ (4 * G + 2 * L))) := by
  obtain ⟨hSupport, h000, h111, h012, h102⟩ :=
    mme_complete_split_112_concrete_four_block_certificate (K := K) q
  apply mme_complete_split_primary_hash_family_restricted_Ctensor_certificate
    (T := coupledObj K q) (ell := 2)
    q (grading K q) family hSupport h000 h111 h012 h102
    (liftedCoordBasis K q) (liftedCoordGrade q) ?_
    (fun mode ↦ fineWord mode ∘ liftedCoordGrade q mode) beta epsilon ?_
  · intro mode a j hne
    exact TensorObj.TypeGrading.blockProj_apply_mem_ne
      (grading K q) mode a (liftedCoordGrade q mode j) hne.symm
      (liftedCoordBasis K q mode j)
      ((mme_complete_split_112_coupled_basis_label_certificate K q).2.2.2 mode j)
  · intro mode w hnot a h
    exact mme_complete_split_112_disallowed_word_mismatches_exact_address.1
      N L G p hLG hLp mode (liftedCoordGrade q mode) (beta mode)
      (hbeta mode) epsilon w hnot (componentExactAddress family a h)
