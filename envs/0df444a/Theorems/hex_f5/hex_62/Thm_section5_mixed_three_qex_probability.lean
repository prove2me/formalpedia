-- Prove2me | Theorems.hex_f5.hex_62.Thm_section5_mixed_three_qex_probability
-- name    : section5_mixed_three_qex_probability
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T20:05:33.232877+00:00
-- url     : https://prove2.me/theorems/f562f26a-a5eb-49a1-a6b2-55237eeacd48
-- title:
--   Mixed-data event law for three QEX states
-- statement:
--   Let E identify a finite basis I with α times three labelled example spaces, σ any complex α×α matrix, w∈R^n, and U implement a basis permutation F. Form the reindexed density matrix ρ from σ tensored with the three-QEX pure density. For a decidable event P, $$\operatorname{probMixed}(U,\rho,P)=\sum_{d,x_1,x_2,x_3}\mathbf1_{P(F(E^{-1}(d,L_w(x_1),L_w(x_2),L_w(x_3))))}\operatorname{Re}\sigma_{dd}\prod_{r=1}^3p(x_r).$$ Here p is the finite Gaussian spatial law and L_w appends the true negative-label bit; no positivity or trace hypothesis is required for this identity.
-- source:
--   Original auxiliary result supporting Krivcenko, Nguyen and de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, https://arxiv.org/html/2609.40331v3, Section 5; this metadata does not claim the paper states this auxiliary lemma verbatim. Exact formalization: Solutions/Section5MixedQEXMeasurement.lean, lines 28–37.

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
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_f1.hex_a6.Def_Section5Verified_Section5MixedQEXMeasurement
import Definitions.hex_10.hex_19.Def_Section5Verified_Section5OrientationDecision
import Definitions.hex_d1.hex_29.Def_Section5Verified_Section5ThreeQEXMeasurement
import Mathlib
import Theorems.hex_ca.hex_dd.Thm_section5_basis_permutation_conjugation
import Theorems.hex_48.hex_99.Thm_section5_three_qex_weighted_measurement
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement QuantumLTF.Example
open scoped ComplexConjugate

theorem section5_mixed_three_qex_probability {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] {n q : ℕ}
    (E : ι ≃ α × (Qubits (n*q+1) × Qubits (n*q+1) × Qubits (n*q+1)))
    (σ : Matrix α α ℂ) (w : EuclideanSpace ℝ (Fin n))
    (U : Matrix ι ι ℂ) (F : Equiv.Perm ι) (hact : ∀ z, act U (ket z)=ket (F z))
    (P : ι → Prop) [DecidablePred P] :
    probMixed U (section5_mixed_qex_density E σ w) P=
      ∑ d : α, ∑ x : Qubits (n*q) × Qubits (n*q) × Qubits (n*q),
        if P (F (E.symm (d,section5_labelled_three_qex_outcome w x))) then
          (σ d d).re*section5_three_qex_weight n q x else 0 := by sorry
