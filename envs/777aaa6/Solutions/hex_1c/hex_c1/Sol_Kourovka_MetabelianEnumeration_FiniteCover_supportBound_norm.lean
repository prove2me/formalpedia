-- Prove2me | solution 1 for Kourovka.MetabelianEnumeration.FiniteCover.supportBound_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T08:08:18.144619+00:00
-- url     : https://prove2.me/submissions/c86bb3ae-530e-41a6-85cb-621f6bcab00a

import Definitions.hex_70.hex_94.Def_Kourovka_Collection_CollectionGeometry
import Definitions.hex_9a.hex_ed.Def_Kourovka_Modules_TamenessCompactness
import Definitions.hex_78.hex_28.Def_Kourovka_Covers_CoverMargin
import Theorems.hex_bd.hex_53.Thm_Kourovka_MetabelianEnumeration_FiniteCover_supportLengths_nonneg
import Theorems.hex_fa.hex_b2.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_abs_unitSign
import Theorems.hex_99.hex_ca.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_conjugate_one
import Theorems.hex_a4.hex_0c.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_euclidean_add
import Theorems.hex_b0.hex_0c.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_euclidean_neg
import Theorems.hex_cc.hex_b7.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_euclidean_norm_abs
import Theorems.hex_a0.hex_49.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_euclidean_norm_le_sum
import Theorems.hex_ea.hex_b3.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_not_precedes_self
import Theorems.hex_11.hex_7b.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_raise_lower
import Theorems.hex_e8.hex_7c.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_raise_snoc_castSucc
import Theorems.hex_0c.hex_f1.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_raise_snoc_last
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.abs_unitSign
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.conjugate_one
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.euclidean_add
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.euclidean_neg
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.euclidean_norm_abs
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.not_precedes_self
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.raise_lower
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.raise_snoc_castSucc
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.raise_snoc_last



set_option autoImplicit true
open Kourovka Kourovka.MetabelianEnumeration Kourovka.MetabelianEnumeration.FiniteCover
open Collection ConeVerifier TamenessCompactness
namespace Kourovka.MetabelianEnumeration.FiniteCover
theorem _root_.solution {k a : ℕ} (data : Datum k a) :
    ∀ p ∈ data.polynomials, ∀ term ∈ p.2, ‖euclidean term.1‖ ≤ (supportBound data : ℝ) := by
  intro p hp term ht
  have hmem : supportLength term.1 ∈ supportLengths data :=
    List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨term, ht, rfl⟩⟩
  have h := List.single_le_sum (supportLengths_nonneg data) _ hmem
  have hlen : supportLength term.1 ≤ supportBound data := by dsimp [supportBound]; linarith
  dsimp [supportLength] at hlen
  have hlen' : (∑ i, |(term.1 i : ℝ)|) ≤ (supportBound data : ℝ) := by
    exact_mod_cast hlen
  exact (euclidean_norm_le_sum term.1).trans hlen'
end Kourovka.MetabelianEnumeration.FiniteCover
