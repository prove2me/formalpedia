-- Prove2me | Theorems.hex_f5.hex_3b.Thm_ManyBodyChirality_z5_example
-- name    : ManyBodyChirality.z5_example
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:43.96036+00:00
-- url     : https://prove2.me/theorems/f53ba3bb-819a-565a-a979-c4d18646d64c
-- title:
--   The $\mathbb Z_5^{(1)}$ state is LU-imaginary but not LO-chiral
-- statement:
--   The $\mathbb Z_5^{(1)}$ honeycomb stabilizer mixed state ($d=5$, $k=1$) is LU-imaginary but not LO-chiral.
--
--   It is the simplest example separating imaginarity from chirality: $5\equiv1\pmod4$, so $\mathcal A_5^{(1)}$ is mirror invariant.
--
--   Differences from the source:
--   - reading: a single many-body state $\rho$ is LO-chiral / LU-imaginary (Definitions 1, 4) → a property of the family $m\mapsto\rho_m$ of honeycomb tori: depth $r$, gate range $s$ and ancilla dimension are fixed first, and the condition holds on every torus beyond some size; reason: on a single finite lattice every unitary is a finite-depth circuit and $\rho$, $\rho^*$ have the same spectrum, so the notion only has content for a family; the negation is the existence of uniform $(r,s,D)$ with maps on arbitrarily large tori
--   - reading: the honeycomb lattice of Definition 5 (no boundary condition stated) → the honeycomb torus with $L=3(m+1)$ faces per side; reason: the paper fixes no boundary condition; $3\mid L$ keeps the face 3-colouring and the bipartition global
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, p. 9, after Result 3

import Mathlib
import Definitions.hex_5f.hex_eb.Def_ManyBodyChirality_LocalCircuit

open Matrix

namespace ManyBodyChirality

/-- **The `ℤ_5^{(1)}` example** (arXiv:2606.20472v1, p. 9, after Result 3). The `ℤ_5^{(1)}`
honeycomb stabilizer mixed state is LU-imaginary but not LO-chiral. -/
theorem z5_example : LUImaginary 5 (rho 5 1) ∧ ¬ LOChiral 5 (rho 5 1) := by sorry

end ManyBodyChirality
