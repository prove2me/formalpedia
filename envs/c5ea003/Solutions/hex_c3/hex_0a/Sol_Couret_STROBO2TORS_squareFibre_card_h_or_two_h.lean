-- Prove2me | solution 1 for Couret.STROBO2TORS.squareFibre_card_h_or_two_h
-- status  : ACCEPTED   (prove)
-- author  : @alexcour
-- created : 2026-11-08T19:52:28.58982+00:00
-- url     : https://prove2.me/submissions/fa9fb116-c4bf-4651-a9e4-3f07cca91655

import Aesop
import Definitions.hex_20.hex_20.Def_Couret_Strobo2TorsCardinality_32b8061f8d58
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Tauto
import Theorems.hex_6b.hex_93.Thm_Couret_STROBO2TORS_distinct_doubles_no_exception
import Theorems.hex_95.hex_0f.Thm_Couret_STROBO2TORS_paired_orbits_disjoint
import Theorems.hex_fd.hex_6d.Thm_Couret_STROBO2TORS_paired_squareFibre_eq
import Theorems.hex_7a.hex_0d.Thm_Couret_STROBO2TORS_paired_support_card_three
import Theorems.hex_17.hex_ff.Thm_Couret_STROBO2TORS_reflected_support_card_three
import Theorems.hex_17.hex_3e.Thm_Couret_STROBO2TORS_same_doubles_no_exception
import Theorems.hex_d3.hex_93.Thm_Couret_STROBO2TORS_squareFibre_eq_orbit_of_no_exception
import Theorems.hex_25.hex_d0.Thm_Couret_STROBO2TORS_torsionOrbit_card
import Definitions.hex_2b.hex_f1.Def_Couret_Strobo2TorsCore_3589e2e5b464
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false

namespace Couret.STROBO2TORS

variable {G : Type*} [AddCommGroup G] [DecidableEq G]























section Finite

variable [Fintype G]































theorem paired_squareFibre_card (a b d : G)
    (hd : d + d = 0) (hd0 : d ≠ 0) (hab : a + a ≠ b + b) :
    (squareFibre ({a, b, b + d} : Finset G)).card =
      if ((b - a) + (b - a)) + (b - a) = 0 ∨
        ((b - a) + (b - a)) + (b - a) = d then
        2 * (twoTorsion : Finset G).card else (twoTorsion : Finset G).card := by
  rw [paired_squareFibre_eq a b d hd hd0 hab]
  split_ifs with h3
  · rw [Finset.card_union_of_disjoint (paired_orbits_disjoint a b d hd hab),
      torsionOrbit_card _ (paired_support_card_three a b d hd hd0 hab),
      torsionOrbit_card _ (reflected_support_card_three a b d hd hd0 hab h3)]
    omega
  · exact torsionOrbit_card _ (paired_support_card_three a b d hd hd0 hab)

/-- Global fibre-size dichotomy for finite abelian groups and actual ordered squares. -/
theorem p2m_local_squareFibre_card_h_or_two_h (S : Finset G) (hS : S.card = 3) :
    (squareFibre S).card = (twoTorsion : Finset G).card ∨
      (squareFibre S).card = 2 * (twoTorsion : Finset G).card := by
  rcases card_three_doubling_shapes S hS with
    ⟨a, b, c, hs, hab, hac, hbc⟩ | ⟨a, b, c, hs, hab, hac⟩ |
      ⟨a, b, d, hd, hd0, hab, hs⟩
  · left
    rw [squareFibre_eq_orbit_of_no_exception S hS
      (distinct_doubles_no_exception S hS a b c hs hab hac hbc)]
    exact torsionOrbit_card S hS
  · left
    rw [squareFibre_eq_orbit_of_no_exception S hS
      (same_doubles_no_exception S hS a b c hs hab hac)]
    exact torsionOrbit_card S hS
  · rw [hs, paired_squareFibre_card a b d hd hd0 hab]
    split_ifs <;> simp
















/-! ## Exceptional offsets for a fixed nonzero 2-torsion direction

This section identifies and counts possible DIFFERENCES b-a for a fixed
direction d. These offset counts are separate from the global fibre counts
proved in Strobo2TorsEnumeration and the exceptional zero-free counts proved
in Strobo2TorsZeroFree. An offset count alone is not a count of fibres.
-/























end Finite
end Couret.STROBO2TORS



universe p2m_u_0
theorem solution : ∀ {G : Type p2m_u_0} [inst : AddCommGroup.{p2m_u_0} G] [inst_1 : DecidableEq.{p2m_u_0 + 1} G]
  [inst_2 : Fintype.{p2m_u_0} G] (S : Finset.{p2m_u_0} G),
  @Eq.{1} Nat (@Finset.card.{p2m_u_0} G S) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
    Or
      (@Eq.{1} Nat
        (@Finset.card.{p2m_u_0} (Finset.{p2m_u_0} G) (@Couret.STROBO2TORS.squareFibre.{p2m_u_0} G inst inst_1 inst_2 S))
        (@Finset.card.{p2m_u_0} G (@Couret.STROBO2TORS.twoTorsion.{p2m_u_0} G inst inst_1 inst_2)))
      (@Eq.{1} Nat
        (@Finset.card.{p2m_u_0} (Finset.{p2m_u_0} G) (@Couret.STROBO2TORS.squareFibre.{p2m_u_0} G inst inst_1 inst_2 S))
        (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
          (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
          (@Finset.card.{p2m_u_0} G (@Couret.STROBO2TORS.twoTorsion.{p2m_u_0} G inst inst_1 inst_2)))) := @_root_.Couret.STROBO2TORS.p2m_local_squareFibre_card_h_or_two_h

