-- Prove2me | solution 1 for Kourovka.MetabelianEnumeration.FiniteCover.Collection.snoc_mem_of_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T08:03:33.247937+00:00
-- url     : https://prove2.me/submissions/b5a98aa2-64ae-4061-aad0-57470a4e5bcf

import Definitions.hex_d1.hex_e0.Def_Kourovka_Covers_FiniteCover
import Mathlib.Algebra.Group.Conj
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Subgroup.Centralizer
import Definitions.hex_6a.hex_b3.Def_Kourovka_Collection_Collection
import Theorems.hex_99.hex_ca.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_conjugate_one
import Theorems.hex_e8.hex_7c.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_raise_snoc_castSucc
import Theorems.hex_0c.hex_f1.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_raise_snoc_last
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.conjugate_one
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.raise_snoc_castSucc
attribute [local simp] Kourovka.MetabelianEnumeration.FiniteCover.Collection.raise_snoc_last

set_option autoImplicit true
open Kourovka Kourovka.MetabelianEnumeration Kourovka.MetabelianEnumeration.FiniteCover Kourovka.MetabelianEnumeration.FiniteCover.Collection
variable {G : Type*} [Group G]
namespace Kourovka.MetabelianEnumeration.FiniteCover.Collection
theorem _root_.solution {k : ℕ} {B : Set (Lattice (k + 1))} (hB : Solid B)
    {v : Lattice k} {m r : ℤ} (hv : Fin.snoc v m ∈ B) (hr : |r| ≤ |m|) :
    Fin.snoc v r ∈ B := by
  apply hB _ _ hv
  intro i
  cases i using Fin.lastCases <;> simp [hr]
end Kourovka.MetabelianEnumeration.FiniteCover.Collection
