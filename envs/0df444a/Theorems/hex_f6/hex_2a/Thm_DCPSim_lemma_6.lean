-- Prove2me | Theorems.hex_f6.hex_2a.Thm_DCPSim_lemma_6
-- name    : DCPSim.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:11.994287+00:00
-- url     : https://prove2.me/theorems/f62afef6-c6c0-596a-9cff-a78e27df4b80
-- title:
--   Lemma 6 — a DCP operator commutes or anticommutes with every $Z$-string
-- statement:
--   For a DCP operator $L$ and a product of Pauli $Z$ operators $z=Z(v)$, $Lz=zL$ or $Lz=-zL$.
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Lemma 6, p. 14

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

namespace DCPSim

/-- arXiv:2610.06811v1, Lemma 6, p. 14. A DCP operator `L` and a product of Pauli `Z` operators
`z = Z(v)` either commute or anticommute: `Lz = ±zL`. -/
theorem lemma_6 {n : ℕ} (L : Mat n) (hL : IsDCP L) (v : Bits n) :
    L * Zs v = Zs v * L ∨ L * Zs v = -(Zs v * L) := by sorry

end DCPSim
