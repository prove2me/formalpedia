-- Prove2me | solution 1 for Kourovka.MetabelianEnumeration.EpimorphismEnumeration.checkData_complete
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T08:36:00.853068+00:00
-- url     : https://prove2.me/submissions/187c6c04-b004-4ac0-9be7-07eda2c73bbb

import Definitions.hex_54.hex_87.Def_Kourovka_Certificates_EpimorphismSemantics
import Definitions.hex_5e.hex_c8.Def_Kourovka_Enumeration_EnumerationCofinality
import Definitions.hex_ae.hex_05.Def_Kourovka_Covers_ComputableCoverSemantics
import Definitions.hex_15.hex_ed.Def_Kourovka_Covers_ComputableCoverBounds
import Definitions.hex_cd.hex_b8.Def_Kourovka_Enumeration_EpimorphismEnumeration
import Theorems.hex_7e.hex_4c.Thm_Kourovka_MetabelianEnumeration_ComputableCoverBounds_presentation_wellFormed
import Theorems.hex_f7.hex_ae.Thm_Kourovka_MetabelianEnumeration_ComputableCoverSemantics_presentation_epimorphism
import Theorems.hex_5b.hex_ce.Thm_Kourovka_MetabelianEnumeration_ComputableEnumeration_encoded_cover_cofinal
import Theorems.hex_18.hex_e8.Thm_Kourovka_MetabelianEnumeration_ComputableEpimorphism_checkEpi_correct
import Theorems.hex_f4.hex_15.Thm_Kourovka_MetabelianEnumeration_ComputableIsomorphism_encodeImages_length
import Theorems.hex_e6.hex_e1.Thm_Kourovka_MetabelianEnumeration_ComputableIsomorphism_interpret_encodeImages_getD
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
open Kourovka Kourovka.MetabelianEnumeration Kourovka.MetabelianEnumeration.EpimorphismEnumeration
namespace Kourovka.MetabelianEnumeration.EpimorphismEnumeration
theorem _root_.solution (p : PresentationCode) (hp : WellFormed p)
    (hG : Metabelian (GroupOf p)) : ∃ c : Certificate, checkData p c = true := by
  classical
  by_cases hz : p.1 = 0
  · exact ⟨defaultCertificate, by simp [checkData, hp, hz]⟩
  -- Cofinality supplies a cover, a checked margin, and a surjection onto the input group.
  obtain ⟨data, r, hc, f, hf⟩ := ComputableEnumeration.encoded_cover_cofinal p hG hz
  let R := ComputableCoverData.radius data r
  let q := ComputableCoverWords.presentation data R
  have hq : WellFormed q := ComputableCoverBounds.presentation_wellFormed data R
  -- Move from the finite-alphabet cover to its natural-word presentation.
  obtain ⟨g, hg⟩ := ComputableCoverSemantics.presentation_epimorphism data R
  -- Surjectivity has a finite word certificate, so it can be checked by the predicate.
  obtain ⟨n, hn⟩ := (ComputableEpimorphism.checkEpi_correct (q, p)).mpr
    ⟨hq, hp, f.comp g, hf.comp hg⟩
  refine ⟨((data, r), n), ?_⟩
  simpa only [checkData, source, R, q, hp, hz, decide_true, decide_false,
    Bool.true_and, Bool.false_or, hc, Bool.true_and] using hn
end Kourovka.MetabelianEnumeration.EpimorphismEnumeration
