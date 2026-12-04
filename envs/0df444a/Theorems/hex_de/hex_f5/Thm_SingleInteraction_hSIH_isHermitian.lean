-- Prove2me | Theorems.hex_de.hex_f5.Thm_SingleInteraction_hSIH_isHermitian
-- name    : SingleInteraction.hSIH_isHermitian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-04T15:35:22.083044+00:00
-- url     : https://prove2.me/theorems/def5e941-b7a6-5899-a9de-a300e1502ba5
-- title:
--   Theorem 60, first clause — the interaction $h=Z\otimes Z+X\otimes Y-Y\otimes X$ is Hermitian
-- statement:
--   Let $X,Y,Z$ be the Pauli matrices and let
--
--   $$
--   h=Z\otimes Z+X\otimes Y-Y\otimes X
--   $$
--
--   be the fixed two-qubit interaction of eq. (30) of the paper.
--
--   **Statement.** $h$ is Hermitian: $h^\dagger=h$.
--
--   This is the first clause of Theorem 60, which asserts that the single-interaction Hamiltonian problem $\mathrm{SIH}_2$ with this fixed 2-local *Hermitian* interaction is QMA-complete. It is stated on its own so that the elementary parts of Theorem 60 can be registered separately from membership in QMA and QMA-hardness.
--
--   **Formalization Note.** Two-qubit basis states are functions from $\{0,1\}$ to $\{0,1\}$ and the first tensor factor acts on qubit $0$, as in the definition `SingleInteraction_hSIH`; `IsHermitian` is Mathlib's `Matrix.IsHermitian`.
-- source:
--   Hecker, The Complexity of Single-Interaction Hamiltonians, arXiv:2609.39592 (held version, sha256 19ddc444…), §5.1, p.55, Theorem 60 and eq. (30)

import Mathlib
import Definitions.hex_16.hex_5a.Def_SingleInteraction_hSIH

namespace SingleInteraction

/-- First clause of Theorem 60 (Hecker, *The Complexity of Single-Interaction Hamiltonians*,
arXiv:2609.39592 (held version, sha256 19ddc444…), §5.1, p.55, eq. (30)): the fixed 2-local
interaction `h = Z ⊗ Z + X ⊗ Y − Y ⊗ X` is Hermitian. -/
theorem hSIH_isHermitian : hSIH.IsHermitian := by sorry

end SingleInteraction
