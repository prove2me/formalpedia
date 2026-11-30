-- Prove2me | Theorems.hex_f3.hex_3f.Thm_section5_qex_phase_agreement
-- name    : section5_qex_phase_agreement
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T20:03:52.565781+00:00
-- url     : https://prove2.me/theorems/f33f669e-20e5-4cde-9510-8bfce027e711
-- title:
--   Squared sum of QEX phase states equals four times label agreement
-- statement:
--   Let n,q be natural and w,u∈R^n arbitrary. Let Ψ_w,Ψ_u be normalized finite Gaussian spatial states with their respective homogeneous-threshold phases on the same grid, and let p(z) be normalized grid weights. Then $$\|\Psi_w+\Psi_u\|_2^2=4\sum_zp(z)\mathbf1_{\operatorname{ltf}_{w,0}(\operatorname{grid}(z))=\operatorname{ltf}_{u,0}(\operatorname{grid}(z))}.$$
-- source:
--   Original auxiliary result supporting Krivcenko, Nguyen and de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, https://arxiv.org/html/2609.40331v3, Section 5. Exact formalization: Solutions/Section5SignedOrientationVote.lean, lines 65–69.

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_9f.hex_3c.Def_QuantumLTF_Membership_disagree
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_2c.hex_49.Def_QuantumLTF_Membership_ltf
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_b9.hex_72.Def_Section5Verified_Section5DiscretizationLemma
import Mathlib
import Theorems.hex_e3.hex_43.Thm_section5_phase_amplitude_norm
import Theorems.hex_4e.hex_62.Thm_section5_qex_phase_disagreement
set_option autoImplicit false
open MeasureTheory QAlgorithms QuantumLTF.Example QuantumLTF.Membership

theorem section5_qex_phase_agreement {n q : ℕ} (w u : EuclideanSpace ℝ (Fin n)) :
    ‖section5_qex_phase_input w q+section5_qex_phase_input u q‖^2 =
      4*∑ z : Qubits (n*q),
        if ltf w 0 (gridPoint z) = ltf u 0 (gridPoint z) then
          gridWeight z/(∑ x : Qubits (n*q), gridWeight x) else 0 := by sorry
