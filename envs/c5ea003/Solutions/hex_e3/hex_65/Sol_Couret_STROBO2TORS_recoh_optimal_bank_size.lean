-- Prove2me | solution 1 for Couret.STROBO2TORS.recoh_optimal_bank_size
-- status  : ACCEPTED   (prove)
-- author  : @alexcour
-- created : 2026-11-08T20:43:49.00524+00:00
-- url     : https://prove2.me/submissions/1e9b2430-2313-4183-a4da-4e6196aec7e4

import Aesop
import Definitions.hex_eb.hex_c4.Def_Couret_RecohOptimalBank_e8b60aaa0883
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Theorems.hex_bd.hex_b8.Thm_Couret_STROBO2TORS_recoh_exists_reconstructing_bank_rank_sum
import Theorems.hex_8f.hex_0d.Thm_Couret_STROBO2TORS_recoh_exists_reconstructing_empty_bank
import Theorems.hex_33.hex_41.Thm_Couret_STROBO2TORS_recoh_no_short_reconstructing_bank
import Definitions.hex_38.hex_94.Def_Couret_RecohReconstruction_b9109c17baa8
import Definitions.hex_a0.hex_23.Def_Couret_RecohPrimaryCharacters_3b850762e03a
import Definitions.hex_99.hex_1b.Def_Couret_RecohBinaryLinearTransport_ea1ab9036ae4
import Definitions.hex_38.hex_94.Def_Couret_RecohReconstruction_b9109c17baa8
import Definitions.hex_a0.hex_23.Def_Couret_RecohPrimaryCharacters_3b850762e03a

set_option autoImplicit false

/-!
The optimal size of a fixed bank of individual, labelled complex
Fourier coefficients, given the labelled ordered convolution square of a
three-element support.  Zero is allowed in the support.
-/

namespace Couret.STROBO2TORS

variable {G : Type*} [AddCommGroup G] [DecidableEq G]





variable [Fintype G]







/-- Exact optimality in the fixed labelled-character model: a bank with the
stated budget exists, and every smaller bank fails on actual triple supports.
The classification, primary character construction, nonvanishing and lower
bound are all invoked as proved theorems. -/
theorem p2m_local_recoh_optimal_bank_size
    (r s : ℕ)
    (hcard2 : Nat.card (recohTorsionSubgroup (G := G) 2) = 2 ^ r)
    (hcard3 : Nat.card (recohTorsionSubgroup (G := G) 3) = 3 ^ s)
    (hG3 : 3 ≤ Fintype.card G) :
    (∃ bank : Fin (recohOptimalBudget r s) → AddChar G ℂ,
      Function.Injective (fun S : {S : Finset G // S.card = 3} =>
        recohObservation bank S.1)) ∧
    (∀ k : ℕ, k < recohOptimalBudget r s →
      ∀ bank : Fin k → AddChar G ℂ,
        ¬ Function.Injective (fun S : {S : Finset G // S.card = 3} =>
          recohObservation bank S.1)) := by
  by_cases hr : r = 0
  · have hbudget : recohOptimalBudget r s = 0 := if_pos hr
    rw [hbudget]
    subst r
    refine ⟨recoh_exists_reconstructing_empty_bank hcard2, ?_⟩
    intro k hk
    exact (Nat.not_lt_zero k hk).elim
  · have hbudget : recohOptimalBudget r s = r + s := if_neg hr
    rw [hbudget]
    refine ⟨recoh_exists_reconstructing_bank_rank_sum r s hcard2 hcard3, ?_⟩
    intro k hk bank
    exact recoh_no_short_reconstructing_bank r s k (Nat.pos_of_ne_zero hr)
      hk hcard2 hcard3 hG3 bank

end Couret.STROBO2TORS


universe p2m_u_0
theorem solution : ∀ {G : Type p2m_u_0} [inst : AddCommGroup.{p2m_u_0} G] [inst_1 : DecidableEq.{p2m_u_0 + 1} G]
  [inst_2 : Fintype.{p2m_u_0} G] (r s : Nat),
  @Eq.{1} Nat
      (Nat.card.{p2m_u_0}
        (@Subtype.{p2m_u_0 + 1} G fun x =>
          @Membership.mem.{p2m_u_0, p2m_u_0} G (@AddSubgroup.{p2m_u_0} G (@AddCommGroup.toAddGroup.{p2m_u_0} G inst))
            (@SetLike.instMembership.{p2m_u_0, p2m_u_0}
              (@AddSubgroup.{p2m_u_0} G (@AddCommGroup.toAddGroup.{p2m_u_0} G inst)) G
              (@AddSubgroup.instSetLike.{p2m_u_0} G (@AddCommGroup.toAddGroup.{p2m_u_0} G inst)))
            (@Couret.STROBO2TORS.recohTorsionSubgroup.{p2m_u_0} G inst
              (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
            x))
      (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@Monoid.toPow.{0} Nat Nat.instMonoid))
        (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r) →
    @Eq.{1} Nat
        (Nat.card.{p2m_u_0}
          (@Subtype.{p2m_u_0 + 1} G fun x =>
            @Membership.mem.{p2m_u_0, p2m_u_0} G (@AddSubgroup.{p2m_u_0} G (@AddCommGroup.toAddGroup.{p2m_u_0} G inst))
              (@SetLike.instMembership.{p2m_u_0, p2m_u_0}
                (@AddSubgroup.{p2m_u_0} G (@AddCommGroup.toAddGroup.{p2m_u_0} G inst)) G
                (@AddSubgroup.instSetLike.{p2m_u_0} G (@AddCommGroup.toAddGroup.{p2m_u_0} G inst)))
              (@Couret.STROBO2TORS.recohTorsionSubgroup.{p2m_u_0} G inst
                (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
              x))
        (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@Monoid.toPow.{0} Nat Nat.instMonoid))
          (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) s) →
      @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
          (@Fintype.card.{p2m_u_0} G inst_2) →
        And
          (@Exists.{p2m_u_0 + 1}
            (Fin (Couret.STROBO2TORS.recohOptimalBudget r s) →
              @AddChar.{p2m_u_0, 0} G
                (@SubNegMonoid.toAddMonoid.{p2m_u_0} G
                  (@AddGroup.toSubNegMonoid.{p2m_u_0} G (@AddCommGroup.toAddGroup.{p2m_u_0} G inst)))
                Complex (@Semiring.toMonoid.{0} Complex Complex.instSemiring))
            fun bank =>
            @Function.Injective.{p2m_u_0 + 1, p2m_u_0 + 1}
              (@Subtype.{p2m_u_0 + 1} (Finset.{p2m_u_0} G) fun S =>
                @Eq.{1} Nat (@Finset.card.{p2m_u_0} G S) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
              (Prod.{p2m_u_0, 0} (G → Nat) (Fin (Couret.STROBO2TORS.recohOptimalBudget r s) → Complex)) fun S =>
              @Couret.STROBO2TORS.recohObservation.{p2m_u_0, 0} G inst inst_1
                (Fin (Couret.STROBO2TORS.recohOptimalBudget r s)) bank
                (@Subtype.val.{p2m_u_0 + 1} (Finset.{p2m_u_0} G)
                  (fun S =>
                    @Eq.{1} Nat (@Finset.card.{p2m_u_0} G S)
                      (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                  S))
          (∀ (k : Nat),
            @LT.lt.{0} Nat instLTNat k (Couret.STROBO2TORS.recohOptimalBudget r s) →
              ∀
                (bank :
                  Fin k →
                    @AddChar.{p2m_u_0, 0} G
                      (@SubNegMonoid.toAddMonoid.{p2m_u_0} G
                        (@AddGroup.toSubNegMonoid.{p2m_u_0} G (@AddCommGroup.toAddGroup.{p2m_u_0} G inst)))
                      Complex (@Semiring.toMonoid.{0} Complex Complex.instSemiring)),
                Not
                  (@Function.Injective.{p2m_u_0 + 1, p2m_u_0 + 1}
                    (@Subtype.{p2m_u_0 + 1} (Finset.{p2m_u_0} G) fun S =>
                      @Eq.{1} Nat (@Finset.card.{p2m_u_0} G S)
                        (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                    (Prod.{p2m_u_0, 0} (G → Nat) (Fin k → Complex)) fun S =>
                    @Couret.STROBO2TORS.recohObservation.{p2m_u_0, 0} G inst inst_1 (Fin k) bank
                      (@Subtype.val.{p2m_u_0 + 1} (Finset.{p2m_u_0} G)
                        (fun S =>
                          @Eq.{1} Nat (@Finset.card.{p2m_u_0} G S)
                            (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                        S))) := @_root_.Couret.STROBO2TORS.p2m_local_recoh_optimal_bank_size

