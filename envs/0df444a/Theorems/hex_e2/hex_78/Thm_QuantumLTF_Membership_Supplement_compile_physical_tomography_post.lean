-- Prove2me | Theorems.hex_e2.hex_78.Thm_QuantumLTF_Membership_Supplement_compile_physical_tomography_post
-- name    : QuantumLTF.Membership.Supplement.compile_physical_tomography_post
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T10:50:16.929861+00:00
-- url     : https://prove2.me/theorems/e278a948-9ba0-56b4-8af8-a76e585bdc5c
-- title:
--   Physical reversible tomography postprocessor
-- statement:
--   Place the tomography decoder and the norm comparator on disjoint work registers, preserving the decoded transcript and all unaffected physical wires, and copy the larger-norm component into the estimate register.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Theorems.hex_7b.hex_4c.Thm_section5_reversible_circuit_permutation
import Theorems.hex_a1.hex_00.Thm_QuantumLTF_Membership_Supplement_embed_physical_circuit
import Theorems.hex_56.hex_03.Thm_QuantumLTF_Membership_Supplement_reversible_choose_fixed_point_component
open QAlgorithms QuantumLTF.Membership Thm410Router HKOT23
open QuantumLTF.Membership.Supplement Matrix

open Classical in
theorem QuantumLTF.Membership.Supplement.compile_physical_tomography_post {b m n a total : ℕ} (P : PureTomography b m)
    (hwidth : a+1 = P.width) (iota : Fin n → Qubits b)
    (post : Fin (P.seedBits+m*b+P.workspace) ↪ Fin total)
    (p : Fin (2*a+n+2) ↪ Fin total) (anc : Fin (2*a+n+3) ↪ Fin total)
    (dst : Fin (n*(a+1)) ↪ Fin total) (one temp : Fin total)
    (hp : ∀ i, p i ∉ Set.range post) (ha : ∀ i, anc i ∉ Set.range post)
    (hd : ∀ i, dst i ∉ Set.range post)
    (ho : one ∉ Set.range post) (ht : temp ∉ Set.range post)
    (hpa : ∀ i j, p i ≠ anc j) (htp : temp ∉ Set.range p) (hta : ∀ j, temp ≠ anc j)
    (hot : one ≠ temp) (hop : one ∉ Set.range p) (hpd : ∀ i, dst i ∉ Set.range p) :
    ∃ (C : Circuit gatesRev total) (π : Equiv.Perm (Qubits total))
      (postPerm : Equiv.Perm (Qubits (P.seedBits+m*b+P.workspace))),
      C.size ≤ P.post.size +
        (2*(16*(2*a+n+2)+6)*(n*(a+2)*(a+2)) + 3*(n*(a+1))) ∧
      (∀ z, act C.unitary (ket z) = ket (π z)) ∧
      (∀ z, act P.post.unitary (ket z) = ket (postPerm z)) ∧
      ∀ z : Qubits total, z one = true → z temp = false →
        (∀ j, z (anc j) = false) → (∀ j, z (p j) = false) → (∀ j, z (dst j) = false) →
        let decoded := postPerm (z ∘ post)
        let r : EuclideanSpace ℝ (Fin n) :=
          WithLp.toLp 2 (fun i => fpVal (a+1) P.fractionalBits
            (fun k => decoded (P.realWires (iota i) (k.cast hwidth))))
        let im : EuclideanSpace ℝ (Fin n) :=
          WithLp.toLp 2 (fun i => fpVal (a+1) P.fractionalBits
            (fun k => decoded (P.imagWires (iota i) (k.cast hwidth))))
        (π z ∘ post = decoded) ∧
        (∀ k, k ∉ Set.range post → k ∉ Set.range p → k ∉ Set.range dst → π z k = z k) ∧
        (WithLp.toLp 2 (fun i => fpVal (a+1) P.fractionalBits
            (fun k => π z (dst (finProdFinEquiv (i,k))))) : EuclideanSpace ℝ (Fin n)) =
          if ‖im‖ ≤ ‖r‖ then r else im := by sorry
