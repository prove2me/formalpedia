-- Prove2me | Theorems.hex_f5.hex_98.Thm_Section5OrientationLayout_canonical_orientation_circuit
-- name    : Section5OrientationLayout.canonical_orientation_circuit
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T20:50:29.15033+00:00
-- url     : https://prove2.me/theorems/f598c496-1d3f-4367-8c8d-f0104fe0c730
-- title:
--   Canonical orientation circuit with exact basis-state readout
-- statement:
--   Let n≥1, 2^q≥2^40n² and a,f natural. On the source's canonical orientation layout there is a reversible circuit with $$|C|\le3(128(n+a+34)^4+1)+3+19(a+2)n.$$ For any array x of n (a+1)-bit estimates, any real target w and any triple s of spatial example strings, initializing the canonical split basis with the estimate bits and correctly labelled examples gives a basis output whose decoded vector is exactly oriented(w,estimateVector_f(x),s).
-- source:
--   Original auxiliary result supporting Krivcenko, Nguyen and de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, https://arxiv.org/html/2609.40331v3, Section 5; this metadata does not claim the paper states this auxiliary lemma verbatim. Exact formalization: Solutions/Section5CanonicalOrientation.lean, lines 9–17.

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
import Definitions.hex_2a.hex_4c.Def_QuantumLTF_Membership_Supplement_probMixed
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
import Definitions.hex_84.hex_c8.Def_Section5Verified_Section5BoundedWindow
import Definitions.hex_cd.hex_c9.Def_Section5Verified_Section5FixedPointOutputCircuit
import Definitions.hex_10.hex_19.Def_Section5Verified_Section5OrientationDecision
import Definitions.hex_79.hex_81.Def_Section5Verified_Section5OrientationLayout
import Definitions.hex_46.hex_66.Def_Section5Verified_Section5SignedFixedPointOutput
import Definitions.hex_d1.hex_29.Def_Section5Verified_Section5ThreeQEXMeasurement
import Mathlib
import Theorems.hex_e4.hex_d4.Thm_section5_orientation_postprocessor
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership QuantumLTF.Example
namespace Section5OrientationLayout
end Section5OrientationLayout
open Section5OrientationLayout

theorem Section5OrientationLayout.canonical_orientation_circuit (n q a f : ℕ) (hn : 1 ≤ n)
    (hgrid : (2:ℝ)^40*(n:ℝ)^2 ≤ (2:ℝ)^q) :
    ∃ c : Circuit gatesRev (Section5OrientationLayout.width n q a),
      c.size ≤ (128*(n+a+34)^4+1)*3+3+19*(a+2)*n ∧
      ∀ x : Fin n → Qubits (a+1), ∀ w : EuclideanSpace ℝ (Fin n),
      ∀ s : Qubits (n*q) × Qubits (n*q) × Qubits (n*q),
        ∃ z' : Qubits (Section5OrientationLayout.width n q a),
          act c.unitary (ket ((Section5OrientationLayout.split n q a).symm (Section5OrientationLayout.estimateBits x,section5_labelled_three_qex_outcome w s)))=
            ket z' ∧ Section5OrientationLayout.readout f z'=section5_oriented_direction w (Section5OrientationLayout.estimateVector f x) s := by sorry
