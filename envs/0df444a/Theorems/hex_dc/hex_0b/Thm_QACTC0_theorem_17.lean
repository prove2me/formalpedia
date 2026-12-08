-- Prove2me | Theorems.hex_dc.hex_0b.Thm_QACTC0_theorem_17
-- name    : QACTC0.theorem_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:21:34.625582+00:00
-- url     : https://prove2.me/theorems/dc0ba661-2a76-5d39-90ee-74918249713e
-- title:
--   Theorem 17 — exact preparation of $|W\rangle$ with clean ancillas in constant-depth QAC
-- statement:
--   **Theorem 17.** There are a depth $D$ and a constant $K$ such that for every $n\ge1$ there are $a\le K(n+1)^K$ and a depth-$D$ QAC circuit $U$ on $n+a$ qubits with
--   $$U|0^n\rangle|0^a\rangle=|W\rangle|0^a\rangle,\qquad |W\rangle=\frac1{\sqrt n}\sum_{i\in[n]}|e_i\rangle,$$
--   exactly (no global phase, ancillas returned to $|0\rangle$).
--
--   Differences from the source:
--   - encoding: QAC circuits of one-qubit and generalized Toffoli gates; depth = number of gate layers → the published `GeoQAC.QACCircuit` (one-qubit layers between generalized-CZ layers; depth = number of CZ layers); reason: $U_{\mathrm{AND}}=(I\otimes H)\,CZ\,(I\otimes H)$ and one-qubit layers absorb the Hadamards; same circuits, depth within a constant factor, so constant depth is unchanged
--   - encoding: polynomial size → $a\le K(n+1)^K$ ancillas at fixed depth $D$; reason: qubits $n+a$ polynomial; gates at most $(2D+1)(n+a)$
--   - encoding: $n$ unrestricted → $n\ge1$; reason: $|W\rangle$ is defined for $n\ge1$ only
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Theorem 17, p. 14

import Mathlib
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb
import Definitions.hex_67.hex_ed.Def_QACTC0_WStates

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

namespace QACTC0

/-- **Theorem 17** (arXiv:2601.03243v1, p. 14). There is a constant-depth polynomial-size QAC circuit
`U` with `U|0^n⟩|0^a⟩ = |W⟩|0^a⟩`, `a = poly(n)`: one depth `D` and one `K` such that for every
`n ≥ 1` a depth-`D` QAC circuit on `n + a` qubits, `a ≤ K(n+1)^K`, maps `|0^{n+a}⟩` exactly (no global
phase) to `|W_n⟩ ⊗ |0^a⟩`. -/
theorem theorem_17 :
    ∃ D K : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∃ (a : ℕ) (C : QACCircuit (Fin n ⊕ Fin a) D),
        a ≤ K * (n + 1) ^ K ∧
        C.matrix *ᵥ basisVec (fun _ => false) = padZeros (wState n) := by sorry

end QACTC0
