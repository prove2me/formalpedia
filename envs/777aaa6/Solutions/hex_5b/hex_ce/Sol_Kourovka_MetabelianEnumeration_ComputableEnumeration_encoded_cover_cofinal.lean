-- Prove2me | solution 1 for Kourovka.MetabelianEnumeration.ComputableEnumeration.encoded_cover_cofinal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T08:33:41.972748+00:00
-- url     : https://prove2.me/submissions/3671353f-8750-4de6-bec6-5ef0add574b7

import Definitions.hex_af.hex_11.Def_Kourovka_Enumeration_ComputableEnumeration
import Definitions.hex_fe.hex_5b.Def_Kourovka_Cofinality_Cofinality
import Definitions.hex_5e.hex_c8.Def_Kourovka_Enumeration_EnumerationCofinality
import Theorems.hex_49.hex_07.Thm_Kourovka_MetabelianEnumeration_CofinalCover_finite_presentation_cover_cofinal
import Theorems.hex_e2.hex_1a.Thm_Kourovka_MetabelianEnumeration_ComputableCone_checkMargin_eq
import Theorems.hex_83.hex_c0.Thm_Kourovka_MetabelianEnumeration_ComputableCoverData_decode_encode
import Theorems.hex_bc.hex_ae.Thm_Kourovka_MetabelianEnumeration_ComputableCoverData_decode_supports
import Theorems.hex_f4.hex_15.Thm_Kourovka_MetabelianEnumeration_ComputableIsomorphism_encodeImages_length
import Theorems.hex_e6.hex_e1.Thm_Kourovka_MetabelianEnumeration_ComputableIsomorphism_interpret_encodeImages_getD
import Theorems.hex_79.hex_cc.Thm_Kourovka_MetabelianEnumeration_ConeVerifier_dyadic_margin_search_terminates
import Theorems.hex_fa.hex_b2.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_abs_unitSign
import Theorems.hex_31.hex_43.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_blockWord_finRange
import Theorems.hex_99.hex_ca.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_conjugate_one
import Theorems.hex_a4.hex_0c.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_euclidean_add
import Theorems.hex_b0.hex_0c.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_euclidean_neg
import Theorems.hex_cc.hex_b7.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_euclidean_norm_abs
import Theorems.hex_9a.hex_17.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_lower_shift
import Theorems.hex_05.hex_0b.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_neg_mem_ball
import Theorems.hex_ea.hex_b3.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_not_precedes_self
import Theorems.hex_e7.hex_a0.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_orderedWord_zero
import Theorems.hex_11.hex_7b.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_raise_lower
import Theorems.hex_f4.hex_e5.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_raise_shift
import Theorems.hex_e8.hex_7c.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_raise_snoc_castSucc
import Theorems.hex_0c.hex_f1.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_raise_snoc_last
import Theorems.hex_69.hex_38.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_shiftList_finRange
import Theorems.hex_0e.hex_10.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_shiftList_nil
import Theorems.hex_b6.hex_36.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_shift_zero
import Theorems.hex_1c.hex_5b.Thm_Kourovka_MetabelianEnumeration_HalfspaceLoops_difference_one
import Theorems.hex_49.hex_c3.Thm_Kourovka_MetabelianEnumeration_HalfspaceLoops_evalWord_cons
import Theorems.hex_b9.hex_44.Thm_Kourovka_MetabelianEnumeration_HalfspaceLoops_evalWord_nil
import Theorems.hex_7e.hex_e2.Thm_Kourovka_MetabelianEnumeration_HalfspaceLoops_height_inv
import Theorems.hex_b4.hex_70.Thm_Kourovka_MetabelianEnumeration_HalfspaceLoops_height_letter
import Theorems.hex_98.hex_d9.Thm_Kourovka_MetabelianEnumeration_HalfspaceLoops_height_mul
import Theorems.hex_41.hex_a8.Thm_Kourovka_MetabelianEnumeration_HalfspaceLoops_height_one
import Theorems.hex_1a.hex_ce.Thm_Kourovka_MetabelianEnumeration_SchreierHeights_generatorWord_eval
import Theorems.hex_1a.hex_db.Thm_Kourovka_MetabelianEnumeration_SchreierHeights_schreierKernelEquiv_of
import Theorems.hex_52.hex_04.Thm_Kourovka_Schreier_Transversal_edge_vertex
import Theorems.hex_74.hex_f0.Thm_Kourovka_Schreier_Transversal_evaluate_of
import Theorems.hex_d9.hex_c3.Thm_Kourovka_Schreier_Transversal_presentationEquiv_of
import Theorems.hex_b4.hex_05.Thm_Kourovka_Schreier_Transversal_rep_rep
import Theorems.hex_5b.hex_48.Thm_Kourovka_Schreier_Transversal_rep_vertex
import Theorems.hex_ce.hex_d3.Thm_Kourovka_Schreier_Transversal_rewrite_mk
attribute [local simp] Kourovka.MetabelianEnumeration.ComputableIsomorphism.encodeImages_length
attribute [local simp] Kourovka.MetabelianEnumeration.ComputableIsomorphism.interpret_encodeImages_getD
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.abs_unitSign
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.blockWord_finRange
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.conjugate_one
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.euclidean_add
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.euclidean_neg
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.euclidean_norm_abs
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.lower_shift
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.neg_mem_ball
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.not_precedes_self
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.orderedWord_zero
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.raise_lower
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.raise_shift
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.raise_snoc_castSucc
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.raise_snoc_last
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.shiftList_finRange
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.shiftList_nil
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.shift_zero
attribute [local simp] Kourovka.MetabelianEnumeration.HalfspaceLoops.difference_one
attribute [local simp] Kourovka.MetabelianEnumeration.HalfspaceLoops.evalWord_cons
attribute [local simp] Kourovka.MetabelianEnumeration.HalfspaceLoops.evalWord_nil
attribute [local simp] Kourovka.MetabelianEnumeration.HalfspaceLoops.height_inv
attribute [local simp] Kourovka.MetabelianEnumeration.HalfspaceLoops.height_letter
attribute [local simp] Kourovka.MetabelianEnumeration.HalfspaceLoops.height_mul
attribute [local simp] Kourovka.MetabelianEnumeration.HalfspaceLoops.height_one
attribute [local simp] Kourovka.MetabelianEnumeration.SchreierHeights.generatorWord_eval
attribute [local simp] Kourovka.MetabelianEnumeration.SchreierHeights.schreierKernelEquiv_of
attribute [local simp] Kourovka.Schreier.Transversal.edge_vertex
attribute [local simp] Kourovka.Schreier.Transversal.evaluate_of
attribute [local simp] Kourovka.Schreier.Transversal.presentationEquiv_of
attribute [local simp] Kourovka.Schreier.Transversal.rep_rep
attribute [local simp] Kourovka.Schreier.Transversal.rep_vertex
attribute [local simp] Kourovka.Schreier.Transversal.rewrite_mk



set_option autoImplicit true
set_option autoImplicit false
open Kourovka Kourovka.MetabelianEnumeration Kourovka.MetabelianEnumeration.ComputableEnumeration
namespace Kourovka.MetabelianEnumeration.ComputableEnumeration
theorem _root_.solution (p : PresentationCode) (hG : Metabelian (GroupOf p))
    (hp : p.1 ≠ 0) :
    ∃ (data : DatumCode) (r : ℕ), ComputableCoverData.check data r = true ∧
      ∃ f : FiniteCover.GroupOf (ComputableCoverData.decode data)
        (ComputableCoverData.radius data r) →* GroupOf p, Function.Surjective f := by
  classical
  rcases p with ⟨k, rels⟩
  cases k with
  | zero => exact (hp rfl).elim
  | succ k =>
    obtain ⟨a, ha, data, hcone, hmaps⟩ :=
      CofinalCover.finite_presentation_cover_cofinal
        (rels.map (interpretWord (k + 1))) hG
    cases a with
    | zero => omega
    | succ a =>
      let code := ComputableCoverData.encode data
      obtain ⟨r, hr⟩ := ConeVerifier.dyadic_margin_search_terminates
        (data.polynomials.map TamenessCompactness.polynomialSupport) hcone
      have hcheck : ComputableCoverData.check code r = true := by
        simpa only [ComputableCoverData.check, ComputableCone.checkMargin_eq,
          ComputableCoverData.decode_supports, code, ComputableCoverData.decode_encode] using hr
      obtain ⟨f, hf⟩ := hmaps (ComputableCoverData.radius code r)
      refine ⟨code, r, hcheck, ?_⟩
      rw [show ComputableCoverData.decode code = data from ComputableCoverData.decode_encode data]
      exact ⟨f, hf⟩
end Kourovka.MetabelianEnumeration.ComputableEnumeration
