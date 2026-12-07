-- Prove2me | Theorems.hex_ee.hex_81.Thm_QuantumLTF_Membership_Supplement_qht_signed_mean_circuit
-- name    : QuantumLTF.Membership.Supplement.qht_signed_mean_circuit
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-07T16:03:11.387093+00:00
-- url     : https://prove2.me/theorems/ee816549-be6f-541b-8fef-9873356ab311
-- title:
--   Reversible signed amplitude from a Boolean predicate
-- statement:
--   Given a well-formed Boolean circuit on data and a uniform auxiliary word, prepare the signed average of the Boolean output in the clean signal branch. The data prefix is preserved on every input. An implementation uses at most thirty times the Boolean gate count plus one phase gate and two Hadamard layers.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, Lemma 21, signed-amplitude implementation

import Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
open QAlgorithms QuantumLTF.Membership Thm49Primitives

theorem QuantumLTF.Membership.Supplement.qht_signed_mean_circuit {n b : ℕ} (C : BoolCircuit (n+b) 1) (hC : C.WellFormed) :
    ∃ A : Circuit gates12 ((n+b)+C.size), A.size ≤ 30*C.size+1+2*b ∧
      (∀ y z : Qubits ((n+b)+C.size),
        y ∘ (Fin.castAddEmb b).trans (Fin.castAddEmb C.size) ≠
          z ∘ (Fin.castAddEmb b).trans (Fin.castAddEmb C.size) → A.unitary y z = 0) ∧
      ∀ x : Qubits n,
        act A.unitary (ket (Fin.append (Fin.append x (fun _ : Fin b => false)) (fun _ : Fin C.size => false))) (Fin.append (Fin.append x (fun _ : Fin b => false)) (fun _ : Fin C.size => false)) =
          (((2:ℝ)^b:ℝ):ℂ)⁻¹*(∑ r : Qubits b, if C.eval (Fin.append x r) 0 then (-1:ℂ) else 1) := by sorry
