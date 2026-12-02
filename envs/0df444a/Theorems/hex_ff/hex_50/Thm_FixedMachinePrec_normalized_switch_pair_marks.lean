-- Prove2me | Theorems.hex_ff.hex_50.Thm_FixedMachinePrec_normalized_switch_pair_marks
-- name    : FixedMachinePrec.normalized_switch_pair_marks
-- status  : Proved
-- author  : @kj
-- created : 2026-12-02T07:54:13.816902+00:00
-- url     : https://prove2.me/theorems/ff50d718-6c11-5b24-8622-88d2bf56bc86
-- title:
--   Normalized promotion marks for a switched qualifier pair
-- statement:
--   For a feasible nonempty switched domain whose nonqualifiers descend from its exterior boundary, construct a normalized four-block schedule, the retained marks of the qualifier promotions, and an actual center. Each mark and every common pre-promotion cutoff has a two-atom flat carry. A strictly moving edge has a spare job; the separately appended exhausted center is distinguished explicitly.
-- source:
--   K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, arXiv:2611.09392v1, §7.3, retained separator positions and center; §7.5, construction of the annotated hierarchy.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem normalized_switch_pair_marks {N m : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p] (hp : IsStrictOrder' p) (rank : Fin N → ℕ) (hr : IsTopoRank p rank)
    (W P G D : Finset (Fin N)) (h : ℕ) (hh : h ≤ N+1)
    (hpP : IsIdealIn p Finset.univ P) (upD : ∀ x ∈ D, ∀ y, p x y → y ∈ D)
    (birth : W \ D ⊆ G)  (ext : Finset (Fin N))
    (extUp : ∀ x ∈ ext, ∀ y ∈ W, p x y → y ∈ ext) (hf : ∃ S, IsFullSchedule p m W S) (hm : 3 ≤ m) (hn : W.Nonempty) :
    let Q := (G ∩ Atom.rankSuffixSet rank h) ∪ D
    (W ∩ Q ⊆ P) → (W \ Q ⊆ ext) →
    ∃ (A B C T : List (Fin N)) (S : List (Finset (Fin N))) (marks : List ℕ) (c : ℕ),
      let pri := A++B++C++T
      IsPriorityList p W pri ∧ IsNormalized p m W pri S ∧ (∀ l ∈ [A,B,C,T], l.Pairwise (fun x y => rank x < rank y)) ∧
      A.toFinset=(W ∩ P) \ Q ∧ B.toFinset=(W ∩ Q) \ D ∧ C.toFinset=W ∩ D ∧ T.toFinset=W \ P ∧
      (0::marks).Pairwise (· < ·) ∧ (0::marks).getLast?=some c ∧ c ∈ marks ∧ Separates p S (W∩P) c ∧
      let flat := fun (F : Finset (Fin N)) => ∃ t, 1 ≤ t ∧ t ≤ N+1 ∧ (F=D ∪ Atom.rankSuffixSet rank t ∨ F=D ∩ Atom.rankSuffixSet rank t)
      let sep := fun F z => if z=0 then (W ∩ (P \ F)) ⊆ ext else Separates p S (W ∩ (P \ F)) z
      (∀ z ∈ marks, 1 ≤ z ∧ z ≤ S.length ∧ ∃ F, flat F ∧ Separates p S (W ∩ (P \ F)) z) ∧
      (0::marks).IsChain (fun a b => ∃ F, flat F ∧ sep F a ∧ sep F b ∧
        ((∃ e ∈ S.getD (b-1) ∅, ∀ y ∈ W \ (W ∩ (P \ F)), ¬p y e) ∨ (a=0 ∧ b=c ∧ W ∩ (P \ F)=W ∩ P))) := by sorry

end FixedMachinePrec
