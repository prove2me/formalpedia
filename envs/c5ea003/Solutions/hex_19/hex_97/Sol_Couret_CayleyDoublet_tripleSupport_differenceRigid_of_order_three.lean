-- Prove2me | solution 1 for Couret.CayleyDoublet.tripleSupport_differenceRigid_of_order_three
-- status  : ACCEPTED   (prove)
-- author  : @alexcour
-- created : 2026-11-08T19:41:18.522193+00:00
-- url     : https://prove2.me/submissions/8897cc67-db8b-42cc-b236-de40bdf4c337

import Definitions.hex_6d.hex_ed.Def_Couret_CayleyDoubletCore_59125eeb43b1
import Mathlib
import Theorems.hex_c6.hex_7c.Thm_Couret_CayleyDoublet_no_cross_collision_of_order_three
import Mathlib

set_option autoImplicit false

/-!
CAYLEY-DOUBLET-CORE (13 October 2026).

These kernel-checkable transport lemmas show that a pair of vertices having
at least two distinct common out-neighbors is intrinsically preserved by
any digraph isomorphism. If every vertex admits a unique *other* vertex
with this property, the mate map and the resulting marked quotient arcs
are natural under isomorphisms.

The hypotheses asserting the existence/uniqueness of mates for a specific
Cayley graph are NOT proved by these abstract lemmas. The arithmetic
specialization and cycle-count obstruction remain separate obligations.
No custom proof assumptions, novel priority or universal square-fibre claim.
-/

namespace Couret.CayleyDoublet

variable {V W : Type*}


















end Couret.CayleyDoublet


/-!
CAYLEY-DOUBLET-QUOTIENT-PERIOD (13 October 2026).

Abstract quotient-period transport, building on the compiled intrinsic-mate
and marked-arc lemmas above. A quotient projection and its deterministic
marked successor are EXPLICIT INPUTS. This does not assume or claim that
a specific cyclic Cayley graph satisfies the quotient hypotheses.

The arithmetic specialization S = {a,b,b+m}, the exceptional order-four
degeneracy, and the gcd cycle counts remain independent obligations.
-/

namespace Couret.CayleyDoublet














end Couret.CayleyDoublet

/-!
CAYLEY-DOUBLET-ARITHMETIC (13 October 2026).

The finite cyclic uniqueness criterion is treated separately: the
necessary difference-rigidity hypothesis is explicit here. This file
does NOT identify that hypothesis with the modular arithmetic condition
for every exceptional support. The common-successor quotient projection
and its translation permutation are formalised below.
-/

namespace Couret.CayleyDoublet

section Arithmetic

variable {G : Type*} [AddCommGroup G]





















end Arithmetic

section ShiftOnQuotient

variable {Q : Type*} [AddCommGroup Q]









end ShiftOnQuotient


end Couret.CayleyDoublet


/-!
CAYLEY-DOUBLET-TWO-COLOUR (13 October 2026).

The successor shared by x and its intrinsic mate and the unique successor
not shared by that mate provide two different marked relations. The
second marked relation is transported by graph isomorphisms just as the
first one is. On induced quotients, the relative iterate of the shared
successor with respect to the nonshared successor is an isomorphism
invariant. Here quotient projections, successor existence and uniqueness
remain explicit hypotheses. No cyclic arithmetic has been imported.
-/

namespace Couret.CayleyDoublet

variable {V W : Type*}












end Couret.CayleyDoublet


/-!
CAYLEY-DOUBLET-SINGLETON-SPECIALIZATION (14 October 2026).

These concrete group-level lemmas identify the intrinsic *nonshared*
successor x+a of the triple support {a,b,b+h}, without assuming
DifferenceRigid. Together with markedArc_quotient_formula they show
the two quotient colours are the translations +a and +b, respectively.

The remaining universal obligation is to derive DifferenceRigid from
the exceptional order-three arithmetic in ZMod (2*m). A claim that the
whole infinite-family theorem is Lean-assembled would be premature.
-/

namespace Couret.CayleyDoublet

section SingletonSpecialization

variable {G : Type*} [AddCommGroup G] [DecidableEq G]












end SingletonSpecialization
end Couret.CayleyDoublet


/-!
CAYLEY-ORDER-THREE-BRIDGE (14 October 2026).

Suppose h has order dividing two and a difference d is nonzero
modulo the subgroup {0,h}, with 3*d equal to 0 or h.
Then the extra order-four collision 2*d ∈ {0,h} is impossible.

This is the arithmetic no-degeneracy lemma needed by the
six-difference classification for {a,b,b+h}. It is NOT YET
the complete proof of DifferenceRigid for that Finset.
-/

namespace Couret.CayleyDoublet

section OrderThreeBridge

variable {G : Type*} [AddCommGroup G]






end OrderThreeBridge
end Couret.CayleyDoublet


/-!
CAYLEY-ORDER-THREE-SIGNED-DIFFERENCES (14 October 2026).
The four cross differences of {a,b,b+h}, written as
d, d+h, -d, -d+h (where d=a-b), are pairwise distinct
whenever d is nontrivial modulo {0,h} and 3*d = 0 or h.
This is a reusable group-level piece of DifferenceRigid.
-/
namespace Couret.CayleyDoublet

section SignedCrossDifferences

variable {G : Type*} [AddCommGroup G]




end SignedCrossDifferences
end Couret.CayleyDoublet


/-!
CAYLEY-TRIPLE-RIGIDITY (14 October 2026).
Enumerate all ordered differences of {a,b,b+h}; under exceptional
order-three arithmetic the only repeated nonzero difference is h.
This is a finite exhaustive symbolic case proof, kernel checked by Lean.
-/
namespace Couret.CayleyDoublet
section ExceptionalTripleRigidity
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The complete pair-difference rigidity needed to reconstruct mates. -/
theorem p2m_local_tripleSupport_differenceRigid_of_order_three
    (a b h : G) (hhalf : h + h = 0) (hne : h ≠ 0)
    (hd0 : a - b ≠ 0) (hdh : a - b ≠ h)
    (hthree : (a - b) + (a - b) + (a - b) = 0 ∨
      (a - b) + (a - b) + (a - b) = h) :
    DifferenceRigid (TripleSupport a b h) h := by
  have ⟨h2zero,h2half⟩ :=
    no_cross_collision_of_order_three (a-b) h hhalf hd0 hdh hthree
  have hneg : -h = h := by
    calc
      -h = -h + (h + h) := by simp [hhalf]
      _ = h := by abel
  intro u v u' v' hu hv hu' hv' huneq hunev heq
  simp only [TripleSupport, Finset.mem_insert, Finset.mem_singleton] at hu hv hu' hv'
  rcases hu with hu0 | hu1 | hu2
  · subst u
    rcases hv with h0 | h1 | h2
    · subst v
      rcases hu' with h0 | h1 | h2
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          exact False.elim (hunev rfl)
        · subst v'
          exact False.elim (hunev rfl)
        · subst v'
          exact False.elim (hunev rfl)
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          exact False.elim (hunev rfl)
        · subst v'
          exact False.elim (hunev rfl)
        · subst v'
          exact False.elim (hunev rfl)
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          exact False.elim (hunev rfl)
        · subst v'
          exact False.elim (hunev rfl)
        · subst v'
          exact False.elim (hunev rfl)
    · subst v
      rcases hu' with h0 | h1 | h2
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          exact False.elim (huneq rfl)
        · subst v'
          exact False.elim (huneq rfl)
        · subst v'
          exact False.elim (huneq rfl)
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          have hz : (a - b) - (b - a) = 0 := sub_eq_zero.mpr heq
          have bad : ((a - b) + (a - b)) - (0) = 0 := by
            calc
              ((a - b) + (a - b)) - (0) = ((a - b) - (b - a)) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (h2zero (sub_eq_zero.mp bad))
        · subst v'
          have hz : (a - b) - (b - b) = 0 := sub_eq_zero.mpr heq
          have bad : (a - b) - (0) = 0 := by
            calc
              (a - b) - (0) = ((a - b) - (b - b)) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (hd0 (sub_eq_zero.mp bad))
        · subst v'
          have hz : (a - b) - (b - (b + h)) = 0 := sub_eq_zero.mpr heq
          have bad : (a - b) - (h) = 0 := by
            calc
              (a - b) - (h) = ((a - b) - (b - (b + h)))- (h + h) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (hdh (sub_eq_zero.mp bad))
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          have hz : (a - b) - ((b + h) - a) = 0 := sub_eq_zero.mpr heq
          have bad : ((a - b) + (a - b)) - (h) = 0 := by
            calc
              ((a - b) + (a - b)) - (h) = ((a - b) - ((b + h) - a)) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (h2half (sub_eq_zero.mp bad))
        · subst v'
          have hz : (a - b) - ((b + h) - b) = 0 := sub_eq_zero.mpr heq
          have bad : (a - b) - (h) = 0 := by
            calc
              (a - b) - (h) = ((a - b) - ((b + h) - b)) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (hdh (sub_eq_zero.mp bad))
        · subst v'
          have hz : (a - b) - ((b + h) - (b + h)) = 0 := sub_eq_zero.mpr heq
          have bad : (a - b) - (0) = 0 := by
            calc
              (a - b) - (0) = ((a - b) - ((b + h) - (b + h))) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (hd0 (sub_eq_zero.mp bad))
    · subst v
      rcases hu' with h0 | h1 | h2
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          exact False.elim (huneq rfl)
        · subst v'
          exact False.elim (huneq rfl)
        · subst v'
          exact False.elim (huneq rfl)
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          have hz : (a - (b + h)) - (b - a) = 0 := sub_eq_zero.mpr heq
          have bad : ((a - b) + (a - b)) - (h) = 0 := by
            calc
              ((a - b) + (a - b)) - (h) = ((a - (b + h)) - (b - a)) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (h2half (sub_eq_zero.mp bad))
        · subst v'
          have hz : (a - (b + h)) - (b - b) = 0 := sub_eq_zero.mpr heq
          have bad : (a - b) - (h) = 0 := by
            calc
              (a - b) - (h) = ((a - (b + h)) - (b - b)) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (hdh (sub_eq_zero.mp bad))
        · subst v'
          have hz : (a - (b + h)) - (b - (b + h)) = 0 := sub_eq_zero.mpr heq
          have bad : (a - b) - (0) = 0 := by
            calc
              (a - b) - (0) = ((a - (b + h)) - (b - (b + h))) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (hd0 (sub_eq_zero.mp bad))
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          have hz : (a - (b + h)) - ((b + h) - a) = 0 := sub_eq_zero.mpr heq
          have bad : ((a - b) + (a - b)) - (0) = 0 := by
            calc
              ((a - b) + (a - b)) - (0) = ((a - (b + h)) - ((b + h) - a)) + (h + h) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (h2zero (sub_eq_zero.mp bad))
        · subst v'
          have hz : (a - (b + h)) - ((b + h) - b) = 0 := sub_eq_zero.mpr heq
          have bad : (a - b) - (0) = 0 := by
            calc
              (a - b) - (0) = ((a - (b + h)) - ((b + h) - b)) + (h + h) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (hd0 (sub_eq_zero.mp bad))
        · subst v'
          have hz : (a - (b + h)) - ((b + h) - (b + h)) = 0 := sub_eq_zero.mpr heq
          have bad : (a - b) - (h) = 0 := by
            calc
              (a - b) - (h) = ((a - (b + h)) - ((b + h) - (b + h))) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (hdh (sub_eq_zero.mp bad))
  · subst u
    rcases hv with h0 | h1 | h2
    · subst v
      rcases hu' with h0 | h1 | h2
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          have hz : (a - a) - (b - a) = 0 := sub_eq_zero.mpr heq.symm
          have bad : (a - b) - (0) = 0 := by
            calc
              (a - b) - (0) = ((a - a) - (b - a)) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (hd0 (sub_eq_zero.mp bad))
        · subst v'
          have hz : (a - b) - (b - a) = 0 := sub_eq_zero.mpr heq.symm
          have bad : ((a - b) + (a - b)) - (0) = 0 := by
            calc
              ((a - b) + (a - b)) - (0) = ((a - b) - (b - a)) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (h2zero (sub_eq_zero.mp bad))
        · subst v'
          have hz : (a - (b + h)) - (b - a) = 0 := sub_eq_zero.mpr heq.symm
          have bad : ((a - b) + (a - b)) - (h) = 0 := by
            calc
              ((a - b) + (a - b)) - (h) = ((a - (b + h)) - (b - a)) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (h2half (sub_eq_zero.mp bad))
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          exact False.elim (huneq rfl)
        · subst v'
          exact False.elim (huneq rfl)
        · subst v'
          exact False.elim (huneq rfl)
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          have hz : ((b + h) - a) - (b - a) = 0 := sub_eq_zero.mpr heq.symm
          have bad : (h) - (0) = 0 := by
            calc
              (h) - (0) = (((b + h) - a) - (b - a)) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (hne (sub_eq_zero.mp bad))
        · subst v'
          have hz : ((b + h) - b) - (b - a) = 0 := sub_eq_zero.mpr heq.symm
          have bad : (a - b) - (h) = 0 := by
            calc
              (a - b) - (h) = (((b + h) - b) - (b - a))- (h + h) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (hdh (sub_eq_zero.mp bad))
        · subst v'
          have hz : ((b + h) - (b + h)) - (b - a) = 0 := sub_eq_zero.mpr heq.symm
          have bad : (a - b) - (0) = 0 := by
            calc
              (a - b) - (0) = (((b + h) - (b + h)) - (b - a)) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (hd0 (sub_eq_zero.mp bad))
    · subst v
      rcases hu' with h0 | h1 | h2
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          exact False.elim (hunev rfl)
        · subst v'
          exact False.elim (hunev rfl)
        · subst v'
          exact False.elim (hunev rfl)
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          exact False.elim (hunev rfl)
        · subst v'
          exact False.elim (hunev rfl)
        · subst v'
          exact False.elim (hunev rfl)
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          exact False.elim (hunev rfl)
        · subst v'
          exact False.elim (hunev rfl)
        · subst v'
          exact False.elim (hunev rfl)
    · subst v
      rcases hu' with h0 | h1 | h2
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          calc
            b - (b + h) = -h := by abel
            _ = h := hneg
        · subst v'
          calc
            b - (b + h) = -h := by abel
            _ = h := hneg
        · subst v'
          calc
            b - (b + h) = -h := by abel
            _ = h := hneg
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          exact False.elim (huneq rfl)
        · subst v'
          exact False.elim (huneq rfl)
        · subst v'
          exact False.elim (huneq rfl)
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          calc
            b - (b + h) = -h := by abel
            _ = h := hneg
        · subst v'
          calc
            b - (b + h) = -h := by abel
            _ = h := hneg
        · subst v'
          calc
            b - (b + h) = -h := by abel
            _ = h := hneg
  · subst u
    rcases hv with h0 | h1 | h2
    · subst v
      rcases hu' with h0 | h1 | h2
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          have hz : (a - a) - ((b + h) - a) = 0 := sub_eq_zero.mpr heq.symm
          have bad : (a - b) - (h) = 0 := by
            calc
              (a - b) - (h) = ((a - a) - ((b + h) - a)) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (hdh (sub_eq_zero.mp bad))
        · subst v'
          have hz : (a - b) - ((b + h) - a) = 0 := sub_eq_zero.mpr heq.symm
          have bad : ((a - b) + (a - b)) - (h) = 0 := by
            calc
              ((a - b) + (a - b)) - (h) = ((a - b) - ((b + h) - a)) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (h2half (sub_eq_zero.mp bad))
        · subst v'
          have hz : (a - (b + h)) - ((b + h) - a) = 0 := sub_eq_zero.mpr heq.symm
          have bad : ((a - b) + (a - b)) - (0) = 0 := by
            calc
              ((a - b) + (a - b)) - (0) = ((a - (b + h)) - ((b + h) - a)) + (h + h) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (h2zero (sub_eq_zero.mp bad))
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          have hz : ((b + h) - a) - (b - a) = 0 := sub_eq_zero.mpr heq
          have bad : (h) - (0) = 0 := by
            calc
              (h) - (0) = (((b + h) - a) - (b - a)) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (hne (sub_eq_zero.mp bad))
        · subst v'
          have hz : (b - b) - ((b + h) - a) = 0 := sub_eq_zero.mpr heq.symm
          have bad : (a - b) - (h) = 0 := by
            calc
              (a - b) - (h) = ((b - b) - ((b + h) - a)) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (hdh (sub_eq_zero.mp bad))
        · subst v'
          have hz : (b - (b + h)) - ((b + h) - a) = 0 := sub_eq_zero.mpr heq.symm
          have bad : (a - b) - (0) = 0 := by
            calc
              (a - b) - (0) = ((b - (b + h)) - ((b + h) - a)) + (h + h) := by abel
              _ = 0 := by rw [hz] <;> simp [hhalf]
          exact False.elim (hd0 (sub_eq_zero.mp bad))
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          exact False.elim (huneq rfl)
        · subst v'
          exact False.elim (huneq rfl)
        · subst v'
          exact False.elim (huneq rfl)
    · subst v
      rcases hu' with h0 | h1 | h2
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          abel
        · subst v'
          abel
        · subst v'
          abel
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          abel
        · subst v'
          abel
        · subst v'
          abel
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          exact False.elim (huneq rfl)
        · subst v'
          exact False.elim (huneq rfl)
        · subst v'
          exact False.elim (huneq rfl)
    · subst v
      rcases hu' with h0 | h1 | h2
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          exact False.elim (hunev rfl)
        · subst v'
          exact False.elim (hunev rfl)
        · subst v'
          exact False.elim (hunev rfl)
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          exact False.elim (hunev rfl)
        · subst v'
          exact False.elim (hunev rfl)
        · subst v'
          exact False.elim (hunev rfl)
      · subst u'
        rcases hv' with h0 | h1 | h2
        · subst v'
          exact False.elim (hunev rfl)
        · subst v'
          exact False.elim (hunev rfl)
        · subst v'
          exact False.elim (hunev rfl)




end ExceptionalTripleRigidity
end Couret.CayleyDoublet


/-!
CAYLEY-TWO-COLOUR-ARITHMETIC-ASSEMBLY (14 October 2026).

This section completes two reusable links:
(1) instantiate the proved exceptional rigid triple with both intrinsic
    quotient colours +a and +b in any additive quotient killing h;
(2) show that two such shift colours cannot be simultaneously conjugate
    if the first marked step is a k-th unshared step in the source
    but not in the target.

The existence of a concrete induced quotient equivalence for an
arbitrary digraph isomorphism, and ZMod (12*r) arithmetic for every r,
are still separate formalization obligations.
-/

namespace Couret.CayleyDoublet

section ExceptionalTwoColourPackage

variable {G Q : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup Q]




end ExceptionalTwoColourPackage

section TwoShiftObstruction

variable {Q R : Type*} [AddCommGroup Q] [AddCommGroup R]






end TwoShiftObstruction
end Couret.CayleyDoublet

universe p2m_u_0
theorem solution : ∀ {G : Type p2m_u_0} [inst : AddCommGroup.{p2m_u_0} G] [inst_1 : DecidableEq.{p2m_u_0 + 1} G] (a b h : G),
  @Eq.{p2m_u_0 + 1} G
      (@HAdd.hAdd.{p2m_u_0, p2m_u_0, p2m_u_0} G G G
        (@instHAdd.{p2m_u_0} G
          (@AddCommMagma.toAdd.{p2m_u_0} G
            (@AddCommSemigroup.toAddCommMagma.{p2m_u_0} G
              (@AddCommMonoid.toAddCommSemigroup.{p2m_u_0} G (@AddCommGroup.toAddCommMonoid.{p2m_u_0} G inst)))))
        h h)
      (@OfNat.ofNat.{p2m_u_0} G (nat_lit 0)
        (@Zero.toOfNat0.{p2m_u_0} G
          (@NegZeroClass.toZero.{p2m_u_0} G
            (@SubNegZeroMonoid.toNegZeroClass.{p2m_u_0} G
              (@SubtractionMonoid.toSubNegZeroMonoid.{p2m_u_0} G
                (@SubtractionCommMonoid.toSubtractionMonoid.{p2m_u_0} G
                  (@AddCommGroup.toDivisionAddCommMonoid.{p2m_u_0} G inst))))))) →
    @Ne.{p2m_u_0 + 1} G h
        (@OfNat.ofNat.{p2m_u_0} G (nat_lit 0)
          (@Zero.toOfNat0.{p2m_u_0} G
            (@NegZeroClass.toZero.{p2m_u_0} G
              (@SubNegZeroMonoid.toNegZeroClass.{p2m_u_0} G
                (@SubtractionMonoid.toSubNegZeroMonoid.{p2m_u_0} G
                  (@SubtractionCommMonoid.toSubtractionMonoid.{p2m_u_0} G
                    (@AddCommGroup.toDivisionAddCommMonoid.{p2m_u_0} G inst))))))) →
      @Ne.{p2m_u_0 + 1} G
          (@HSub.hSub.{p2m_u_0, p2m_u_0, p2m_u_0} G G G
            (@instHSub.{p2m_u_0} G
              (@SubNegMonoid.toSub.{p2m_u_0} G
                (@AddGroup.toSubNegMonoid.{p2m_u_0} G (@AddCommGroup.toAddGroup.{p2m_u_0} G inst))))
            a b)
          (@OfNat.ofNat.{p2m_u_0} G (nat_lit 0)
            (@Zero.toOfNat0.{p2m_u_0} G
              (@NegZeroClass.toZero.{p2m_u_0} G
                (@SubNegZeroMonoid.toNegZeroClass.{p2m_u_0} G
                  (@SubtractionMonoid.toSubNegZeroMonoid.{p2m_u_0} G
                    (@SubtractionCommMonoid.toSubtractionMonoid.{p2m_u_0} G
                      (@AddCommGroup.toDivisionAddCommMonoid.{p2m_u_0} G inst))))))) →
        @Ne.{p2m_u_0 + 1} G
            (@HSub.hSub.{p2m_u_0, p2m_u_0, p2m_u_0} G G G
              (@instHSub.{p2m_u_0} G
                (@SubNegMonoid.toSub.{p2m_u_0} G
                  (@AddGroup.toSubNegMonoid.{p2m_u_0} G (@AddCommGroup.toAddGroup.{p2m_u_0} G inst))))
              a b)
            h →
          Or
              (@Eq.{p2m_u_0 + 1} G
                (@HAdd.hAdd.{p2m_u_0, p2m_u_0, p2m_u_0} G G G
                  (@instHAdd.{p2m_u_0} G
                    (@AddCommMagma.toAdd.{p2m_u_0} G
                      (@AddCommSemigroup.toAddCommMagma.{p2m_u_0} G
                        (@AddCommMonoid.toAddCommSemigroup.{p2m_u_0} G
                          (@AddCommGroup.toAddCommMonoid.{p2m_u_0} G inst)))))
                  (@HAdd.hAdd.{p2m_u_0, p2m_u_0, p2m_u_0} G G G
                    (@instHAdd.{p2m_u_0} G
                      (@AddCommMagma.toAdd.{p2m_u_0} G
                        (@AddCommSemigroup.toAddCommMagma.{p2m_u_0} G
                          (@AddCommMonoid.toAddCommSemigroup.{p2m_u_0} G
                            (@AddCommGroup.toAddCommMonoid.{p2m_u_0} G inst)))))
                    (@HSub.hSub.{p2m_u_0, p2m_u_0, p2m_u_0} G G G
                      (@instHSub.{p2m_u_0} G
                        (@SubNegMonoid.toSub.{p2m_u_0} G
                          (@AddGroup.toSubNegMonoid.{p2m_u_0} G (@AddCommGroup.toAddGroup.{p2m_u_0} G inst))))
                      a b)
                    (@HSub.hSub.{p2m_u_0, p2m_u_0, p2m_u_0} G G G
                      (@instHSub.{p2m_u_0} G
                        (@SubNegMonoid.toSub.{p2m_u_0} G
                          (@AddGroup.toSubNegMonoid.{p2m_u_0} G (@AddCommGroup.toAddGroup.{p2m_u_0} G inst))))
                      a b))
                  (@HSub.hSub.{p2m_u_0, p2m_u_0, p2m_u_0} G G G
                    (@instHSub.{p2m_u_0} G
                      (@SubNegMonoid.toSub.{p2m_u_0} G
                        (@AddGroup.toSubNegMonoid.{p2m_u_0} G (@AddCommGroup.toAddGroup.{p2m_u_0} G inst))))
                    a b))
                (@OfNat.ofNat.{p2m_u_0} G (nat_lit 0)
                  (@Zero.toOfNat0.{p2m_u_0} G
                    (@NegZeroClass.toZero.{p2m_u_0} G
                      (@SubNegZeroMonoid.toNegZeroClass.{p2m_u_0} G
                        (@SubtractionMonoid.toSubNegZeroMonoid.{p2m_u_0} G
                          (@SubtractionCommMonoid.toSubtractionMonoid.{p2m_u_0} G
                            (@AddCommGroup.toDivisionAddCommMonoid.{p2m_u_0} G inst))))))))
              (@Eq.{p2m_u_0 + 1} G
                (@HAdd.hAdd.{p2m_u_0, p2m_u_0, p2m_u_0} G G G
                  (@instHAdd.{p2m_u_0} G
                    (@AddCommMagma.toAdd.{p2m_u_0} G
                      (@AddCommSemigroup.toAddCommMagma.{p2m_u_0} G
                        (@AddCommMonoid.toAddCommSemigroup.{p2m_u_0} G
                          (@AddCommGroup.toAddCommMonoid.{p2m_u_0} G inst)))))
                  (@HAdd.hAdd.{p2m_u_0, p2m_u_0, p2m_u_0} G G G
                    (@instHAdd.{p2m_u_0} G
                      (@AddCommMagma.toAdd.{p2m_u_0} G
                        (@AddCommSemigroup.toAddCommMagma.{p2m_u_0} G
                          (@AddCommMonoid.toAddCommSemigroup.{p2m_u_0} G
                            (@AddCommGroup.toAddCommMonoid.{p2m_u_0} G inst)))))
                    (@HSub.hSub.{p2m_u_0, p2m_u_0, p2m_u_0} G G G
                      (@instHSub.{p2m_u_0} G
                        (@SubNegMonoid.toSub.{p2m_u_0} G
                          (@AddGroup.toSubNegMonoid.{p2m_u_0} G (@AddCommGroup.toAddGroup.{p2m_u_0} G inst))))
                      a b)
                    (@HSub.hSub.{p2m_u_0, p2m_u_0, p2m_u_0} G G G
                      (@instHSub.{p2m_u_0} G
                        (@SubNegMonoid.toSub.{p2m_u_0} G
                          (@AddGroup.toSubNegMonoid.{p2m_u_0} G (@AddCommGroup.toAddGroup.{p2m_u_0} G inst))))
                      a b))
                  (@HSub.hSub.{p2m_u_0, p2m_u_0, p2m_u_0} G G G
                    (@instHSub.{p2m_u_0} G
                      (@SubNegMonoid.toSub.{p2m_u_0} G
                        (@AddGroup.toSubNegMonoid.{p2m_u_0} G (@AddCommGroup.toAddGroup.{p2m_u_0} G inst))))
                    a b))
                h) →
            @Couret.CayleyDoublet.DifferenceRigid.{p2m_u_0} G inst
              (@Couret.CayleyDoublet.TripleSupport.{p2m_u_0} G inst inst_1 a b h) h := @_root_.Couret.CayleyDoublet.p2m_local_tripleSupport_differenceRigid_of_order_three

