-- Prove2me | Theorems.hex_eb.hex_4d.Thm_section5_majority_sign_circuit
-- name    : section5_majority_sign_circuit
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T20:17:59.508019+00:00
-- url     : https://prove2.me/theorems/eb4dbfa8-33ae-4114-b861-fdbd74fb3575
-- title:
--   Majority-controlled fixed-point vector sign circuit
-- statement:
--   Let three vote wires be injective and a distinct control start at zero. Let n input components have width a+1 and output components width a+2, with the source's disjointness conditions for input, output, control and clean (a+3)-bit workspace. On zero outputs and workspace, a reversible circuit preserves all wires outside control and outputs, and writes $$\operatorname{out}'=(-1)^{\operatorname{majority}(v_0,v_1,v_2)}\operatorname{in},\qquad |C|\le3+19(a+2)n,$$ under fixed-point decoding of precision f.
-- source:
--   Original auxiliary result supporting Krivcenko, Nguyen and de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, https://arxiv.org/html/2609.40331v3, Section 5; this metadata does not claim the paper states this auxiliary lemma verbatim. Exact formalization: Solutions/Section5MajoritySignCircuit.lean, lines 11–26. Arithmetic dependencies reuse Robin Kothari’s accepted proof, Prove2Me submission 0ac99132-8635-4775-91de-dd0ad0e55353 (Apache-2.0), in Solutions/Section5LcgArithmeticFoundation.lean; that copied foundation is not a new contribution.

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_d2.hex_05.Def_QuantumLTF_Membership_Supplement_bitonicTrace54
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_c2.hex_8b.Def_QuantumLTF_Membership_Supplement_lcgSym54ArithV2
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_9f.hex_3c.Def_QuantumLTF_Membership_disagree
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_94.hex_b3.Def_QuantumLTF_Membership_fpVal
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_2c.hex_49.Def_QuantumLTF_Membership_ltf
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_cd.hex_c9.Def_Section5Verified_Section5FixedPointOutputCircuit
import Definitions.hex_d7.hex_29.Def_Section5Verified_Section5MajorityCircuit
import Definitions.hex_10.hex_19.Def_Section5Verified_Section5OrientationDecision
import Mathlib
import Theorems.hex_7d.hex_14.Thm_section5_majority_circuit_action
import Theorems.hex_ea.hex_96.Thm_section5_vector_sign_output_circuit
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership

theorem section5_majority_sign_circuit {m n : ℕ} (a f : ℕ)
    (votes : Fin 3 ↪ Fin m) (ctrl : Fin m) (ht : ctrl ∉ Set.range votes)
    (input : Fin n → Fin (a+1) ↪ Fin m) (output : Fin n → Fin (a+2) ↪ Fin m)
    (anc : Fin (a+3) ↪ Fin m)
    (hpair : ∀ i j, i ≠ j → ∀ e b, output i e ≠ output j b)
    (hio : ∀ i j e b, input i e ≠ output j b)
    (hco : ∀ i e, ctrl ≠ output i e) (hca : ∀ e, ctrl ≠ anc e)
    (hoa : ∀ i e b, output i e ≠ anc b) (hic : ∀ i e, input i e ≠ ctrl) :
    ∃ c : Circuit gatesRev m, c.size ≤ 3+19*(a+2)*n ∧
      ∀ z : Qubits m, z ctrl=false → (∀ e, z (anc e)=false) → (∀ i e, z (output i e)=false) →
        ∃ z' : Qubits m, act c.unitary (ket z)=ket z' ∧
          (∀ j, j ≠ ctrl → (∀ i, j ∉ Set.range (output i)) → z' j=z j) ∧
          (WithLp.toLp 2 fun i => readFp (section5_msb_register (output i)) f z')=
            if section5_majority_bit (z (votes 0)) (z (votes 1)) (z (votes 2)) then
              -(WithLp.toLp 2 fun i => readFp (section5_msb_register (input i)) f z)
            else (WithLp.toLp 2 fun i => readFp (section5_msb_register (input i)) f z) := by sorry
