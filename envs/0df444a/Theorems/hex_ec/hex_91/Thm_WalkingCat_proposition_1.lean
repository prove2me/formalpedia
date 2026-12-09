-- Prove2me | Theorems.hex_ec.hex_91.Thm_WalkingCat_proposition_1
-- name    : WalkingCat.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T10:09:13.091681+00:00
-- url     : https://prove2.me/theorems/ec91dfde-90d3-5def-a3cf-be25878a6736
-- title:
--   Proposition 1 — the circuit of Fig. 8(a) implements $T^\dagger$
-- statement:
--   Consider two qubits, an ancilla prepared in the H state $|H\rangle=\cos(\pi/8)|0\rangle+\sin(\pi/8)|1\rangle$ and a data qubit in an arbitrary state $|\psi\rangle$. Run the circuit of Fig. 8(a): measure $Y\otimes Z$ (outcome $m_1$) and, if $m_1$ is non-trivial, apply $Z\otimes S$; then measure $X$ on the ancilla (outcome $m_2$) and, if $m_2$ is non-trivial, apply $Z\otimes Z$. Then for each of the four outcome pairs $(m_1,m_2)$ there is a complex number $c_{m_1m_2}\neq0$ such that for every $|\psi\rangle$ the (unnormalized) output is
--   $$c_{m_1m_2}\;|+\rangle\otimes T^\dagger|\psi\rangle,\qquad T^\dagger=\mathrm{diag}(1,e^{-i\pi/4}).$$
--   That is, the circuit implements $T^\dagger$ on the data qubit in every branch, leaving the ancilla in $|+\rangle$.
--
--   This is the basic gadget by which the architecture applies non-Clifford gates: an H state from a magic factory is consumed using only Pauli measurements and Clifford corrections.
--
--   Differences from the source:
--   - encoding: "implements the gate $T^\dagger$" (global phases ignored, App. G) → for every outcome branch, the branch map sends $|H\rangle\otimes|\psi\rangle$ to $c\,(|+\rangle\otimes T^\dagger|\psi\rangle)$ with one nonzero $c$ independent of $|\psi\rangle$; reason: makes "up to global phase" and the unnormalized branch amplitude explicit, and $c\neq0$ excludes the zero map.
--   - encoding: Pauli measurement with conditioned Clifford gates (Fig. 8 caption) → projectors $(I\pm P)/2$, the gate applied exactly on the outcome $-1$; reason: the standard projective-measurement semantics of the figure.
-- source:
--   arXiv:2604.19481v1, Proposition 1, p. 20; Fig. 8(a), p. 21; proof in App. G, p. 108

import Mathlib
import Definitions.hex_a9.hex_7e.Def_WalkingCat_Gates
import Definitions.hex_94.hex_1c.Def_WalkingCat_Fig8Circuits

namespace WalkingCat

/-- Proposition 1 (arXiv:2604.19481v1, p. 20): the circuit of Fig. 8(a), consuming one `|H⟩`
state, implements `T†`, leaving the ancilla in `|+⟩`, in every outcome branch. -/
theorem proposition_1 : Implements circuitA ketH ketPlus gateT.conjTranspose := by sorry

end WalkingCat
