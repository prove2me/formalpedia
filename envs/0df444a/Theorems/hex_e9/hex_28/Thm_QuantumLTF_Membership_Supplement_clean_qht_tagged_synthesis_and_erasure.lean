-- Prove2me | Theorems.hex_e9.hex_28.Thm_QuantumLTF_Membership_Supplement_clean_qht_tagged_synthesis_and_erasure
-- name    : QuantumLTF.Membership.Supplement.clean_qht_tagged_synthesis_and_erasure
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T23:45:02.723115+00:00
-- url     : https://prove2.me/theorems/e9282713-489b-57d3-aabc-2731283f67fd
-- title:
--   Tagged Hermite synthesis followed by coherent erasure of the degree register
-- statement:
--   On two grid-width registers and additional workspace, the first circuit prepares the sampled Hermite state alongside its degree tag. The second circuit erases this tag and returns the sampled state to the first register. Each stage has error at most half the prescribed tolerance on arbitrary normalized degree superpositions and gate count O(log³ M log(1/δ)). The two estimates include the clean workspace. The internal half tolerance in the source construction can use cutoff D+1 and a larger universal grid constant.
-- source:
--   Jain, Iyer, Somma, Bao and Jordan, Efficient Quantum Hermite Transform, arXiv:2510.04929, Lemmas 22, 25 and 27 and Algorithm 2; Krivcenko, Nguyen and de Wolf, Theorem 5.2 clean-workspace convention.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist

import Definitions.hex_b9.hex_72.Def_Section5Verified_Section5DiscretizationLemma


import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement Classical

theorem QuantumLTF.Membership.Supplement.clean_qht_tagged_synthesis_and_erasure :
    ∃ Cg Cs : ℝ, 0 < Cg ∧ 0 < Cs ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ (a : ℕ) (P Q : Circuit gates12 (q+(q+a))),
          (P.size : ℝ) ≤ Cs*Real.log ((2:ℝ)^q)^3*Real.log (1/δ) ∧
          (Q.size : ℝ) ≤ Cs*Real.log ((2:ℝ)^q)^3*Real.log (1/δ) ∧
          ∀ c : Fin D → ℂ, (∑ k, ‖c k‖^2) = 1 →
            let input := ∑ k : Fin D, c k •
              ket (Fin.append (natToBits q k) (fun _ : Fin (q+a) => false))
            let tagged := ∑ k : Fin D, c k • (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
                (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
                discreteHermiteKet q k (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)
            let erased := ∑ k : Fin D, c k • (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if ∀ j : Fin (q+a), z (Fin.natAdd q j) = false then
                discreteHermiteKet q k (z ∘ Fin.castAddEmb (q+a)) else 0)
            ‖act P.unitary input - tagged‖ ≤ δ/2 ∧
            ‖act Q.unitary tagged - erased‖ ≤ δ/2 := by sorry
