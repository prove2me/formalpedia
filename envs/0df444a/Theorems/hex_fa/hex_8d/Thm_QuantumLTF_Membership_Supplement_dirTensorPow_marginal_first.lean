-- Prove2me | Theorems.hex_fa.hex_8d.Thm_QuantumLTF_Membership_Supplement_dirTensorPow_marginal_first
-- name    : QuantumLTF.Membership.Supplement.dirTensorPow_marginal_first
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T23:53:26.949416+00:00
-- url     : https://prove2.me/theorems/fa8d424b-4c59-5b07-8d64-777570a4c5b9
-- title:
--   Discarding unused direction copies leaves exactly the required input density
-- statement:
--   Trace out the last k copies of the tensor power of a unit direction. On the first m physical registers, the remaining density matrix is exactly the m-copy direction density. The statement uses the bit layout of the public dirTensorPow definition and allows zero used or unused copies.
-- source:
--   Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Theorem 5.6, direction-state input and unused copy layout.

import Mathlib
import Definitions.hex_83.hex_19.Def_QuantumLTF_Membership_Supplement_dirTensorPow
import Definitions.hex_b2.hex_b3.Def_QuantumLTF_Membership_Supplement_IsStateOnSpan
import Definitions.hex_7f.hex_8c.Def_Section5Verified_Section5GridPhaseMatchesQEX

set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement

theorem QuantumLTF.Membership.Supplement.dirTensorPow_marginal_first
    {n : ℕ} (s m k : ℕ) (hn : n ≤ 2^s)
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖=1)
    (x y : Fin m → Qubits s) :
    (∑ z : Fin k → Qubits s,
       dirTensorPow s (m+k) w (flatReg (m+k) s (Fin.append x z)) (flatReg (m+k) s (Fin.append y z))) =
      dirTensorPow s m w (flatReg m s x) (flatReg m s y) := by sorry
