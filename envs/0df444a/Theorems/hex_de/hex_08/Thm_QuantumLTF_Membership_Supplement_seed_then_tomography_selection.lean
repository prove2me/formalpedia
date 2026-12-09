-- Prove2me | Theorems.hex_de.hex_08.Thm_QuantumLTF_Membership_Supplement_seed_then_tomography_selection
-- name    : QuantumLTF.Membership.Supplement.seed_then_tomography_selection
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T00:55:45.980317+00:00
-- url     : https://prove2.me/theorems/de08c352-7f88-580d-a5b3-fe026de338a0
-- title:
--   Exact basis-selection amplitudes from a clean seed
-- statement:
--   A Hadamard layer on a clean seed followed by a tomography selection circuit gives the product of its selected single-copy output amplitudes, multiplied by the uniform-seed amplitude. The selection workspace is returned to zero and one gate is used per seed bit.
-- source:
--   Circuit layout auxiliary for Krivcenko, Nguyen and de Wolf, https://arxiv.org/html/2609.40331v3, Theorems 5.6 and 5.8

import Theorems.hex_21.hex_9f.Thm_QuantumLTF_Membership_Supplement_tomography_selection_action
import Theorems.hex_48.hex_50.Thm_QuantumLTF_Membership_Supplement_circuit_place_on_wires
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Mathlib
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership HKOT23

open Classical in
theorem QuantumLTF.Membership.Supplement.seed_then_tomography_selection {b m : ℕ} (P : PureTomography b m) (hP : P.HasSelectionSemantics) :
    ∃ C : Circuit gates12 (P.seedBits+m*b+P.selectionAncillas),
      C.size = P.seedBits+P.selection.size ∧
      ∀ (u : EuclideanSpace ℂ (Qubits b)) (r : Qubits P.seedBits)
        (y : Fin m → Qubits b) (a : Qubits P.selectionAncillas),
        let emb : Fin P.seedBits ↪ Fin (P.seedBits+m*b+P.selectionAncillas) :=
          (Fin.castAddEmb (m*b)).trans (Fin.castAddEmb P.selectionAncillas)
        let ψ : EuclideanSpace ℂ (Qubits (P.seedBits+m*b+P.selectionAncillas)) :=
          WithLp.toLp 2 fun z =>
            if (∀ i : Fin P.seedBits, z (emb i) = false) ∧
              (∀ i : Fin P.selectionAncillas, z (Fin.natAdd (P.seedBits+m*b) i) = false) then
              ∏ j : Fin m, u (fun i : Fin b =>
                z ((Fin.natAdd P.seedBits (finProdFinEquiv (j,i))).castAdd P.selectionAncillas))
            else 0
        let c : ℂ := (((Real.sqrt 2)⁻¹ ^ P.seedBits : ℝ) : ℂ)
        Complex.normSq c = (Fintype.card (Qubits P.seedBits):ℝ)⁻¹ ∧
        act C.unitary ψ (Fin.append (Fin.append r (PureTomography.flatSamples y)) a) =
          if a = (fun _ => false) then c * ∏ j, act (P.basisCircuit r j).unitary u (y j) else 0 := by sorry
