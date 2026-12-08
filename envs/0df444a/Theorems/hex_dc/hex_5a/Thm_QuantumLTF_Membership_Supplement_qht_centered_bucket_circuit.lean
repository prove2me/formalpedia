-- Prove2me | Theorems.hex_dc.hex_5a.Thm_QuantumLTF_Membership_Supplement_qht_centered_bucket_circuit
-- name    : QuantumLTF.Membership.Supplement.qht_centered_bucket_circuit
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-07T19:41:07.440088+00:00
-- url     : https://prove2.me/theorems/dc5a2650-4f41-57d9-ae87-fbcead255ff5
-- title:
--   Uniform preparation on a degree-dependent centered dyadic interval
-- statement:
--   For a register of $q$ sample bits and a degree $k$, let $w=2+\lfloor(q+\lfloor\log_2(k+1)\rfloor)/2\rfloor$. Assume each requested degree has $2\leq w\leq q$. Construct one circuit, controlled coherently by the degree tag, with quadratic gate and work cost in $q$, that produces the uniform state over the integer interval centered at $2^{q-1}$ of cardinality $2^w$. The degree tag stays read-only and the workspace returns exactly to zero on all designated inputs.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, Lemma 23

import Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation
import Definitions.hex_b4.hex_92.Def_Section5Verified_HermiteProposalProfile
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership QuantumLTF.Membership.Supplement Thm49Primitives MeasureTheory Section5Verified.HermiteProposal

theorem QuantumLTF.Membership.Supplement.qht_centered_bucket_circuit :
    ∃ c : ℕ, ∀ q D : ℕ, (∀ k : Fin D, 2 ≤ (q+(k.val+1).log2)/2+2 ∧
        (q+(k.val+1).log2)/2+2 ≤ q) → D ≤ 2^q →
      ∃ (a : ℕ) (U : Circuit gates12 (q+(q+a))),
        U.size+a ≤ c*(q+1)^2 ∧ qhtPreservesTag U ∧
        ∀ (k : Fin D) (y : Qubits (q+(q+a))),
          let w := (q+(k.val+1).log2)/2+2
          act U.unitary (qhtTagInput q a k) y =
            if ∃ z : Qubits q, y = Fin.append (natToBits q k) (Fin.append z (fun _ : Fin a => false)) ∧
                2^(q-1) ≤ bitsValue z+2^(w-1) ∧ bitsValue z < 2^(q-1)+2^(w-1) then
              (Real.sqrt ((2:ℝ)^w):ℂ)⁻¹ else 0 := by sorry
