-- Prove2me | Theorems.hex_dd.hex_20.Thm_DenserPlanarSC_lemma_6
-- name    : DenserPlanarSC.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:43.881221+00:00
-- url     : https://prove2.me/theorems/dd20f8e5-9c4e-529c-90a5-38ff5ecab6d8
-- title:
--   Lemma 6 — multiplexed controlled-$R_Z$ from one controlled $b$-bit adder (E7)
-- statement:
--   Let $b>0$ and let $A$ be any $b$-bit quantum-quantum adder. The circuit
--   $$\Big(\bigotimes_{j}\mathrm{CNOT}_{\mathrm{tgt},\mathcal F_j}\Big)\cdot\big(|0\rangle\langle0|_{\rm ctrl}\otimes I+|1\rangle\langle1|_{\rm ctrl}\otimes A_{a,\mathcal F}\big)\cdot\Big(\bigotimes_{j}\mathrm{CNOT}_{\mathrm{tgt},\mathcal F_j}\Big),$$
--   which uses a single controlled $b$-bit adder, acts on every state of the address register and the two-qubit register $c=(\mathrm{ctrl},\mathrm{tgt})$, with the phase-gradient register in $|\mathcal F_b\rangle$, as $MCR_Z$ with angles $\theta_x=2\pi x/2^b$, leaving $|\mathcal F_b\rangle$ unchanged: for every $x\in[0,2^b)$ and every two-qubit $|\varphi\rangle_c$ it maps $|x\rangle_a|\mathcal F_b\rangle|\varphi\rangle_c$ to $|x\rangle_a|\mathcal F_b\rangle\otimes\mathrm{diag}(1,1,e^{i2\pi x/2^b},e^{-i2\pi x/2^b})_c|\varphi\rangle_c$ (E7).
--
--   Differences from the source:
--   - reading: (E7) $MCR_{Z\,a,c}|x\rangle_a\otimes I_c=|x\rangle_a\otimes\mathrm{diag}(1,1,e^{i2\pi x/2^b},e^{-i2\pi x/2^b})_c$, without the register $\mathcal F$ → the register $\mathcal F$ in $|\mathcal F_b\rangle$ is present and left unchanged, as in Lemma 5; reason: the proof replaces GRAD in Lemma 5 by its controlled version, which consumes $|\mathcal F_b\rangle$; (E7) omits it from the notation
--   - reading: "can be implemented using a single $b$-bit controlled adder" → the circuit of Lemma 5 with the adder controlled by ctrl, for every adder, equals $MCR_Z$; reason: the proof's construction; the clause is a circuit identity
--   - encoding: the two-qubit register $c$ and its matrix basis → $c=(\mathrm{ctrl},\mathrm{tgt})$ in the order $00,01,10,11$; every vector of the address register and $c$; reason: this ordering is the one in which (E7) is diagonal as printed; linearity gives every $|x\rangle|\varphi\rangle$
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Lemma 6, p. 87

import Mathlib
import Definitions.hex_37.hex_f2.Def_DenserPlanarSC_PhaseGradient
import Definitions.hex_12.hex_98.Def_DenserPlanarSC_MultiplexedRotation

set_option autoImplicit false

noncomputable section

open Matrix

namespace DenserPlanarSC

/-- **Lemma 6** (Multiplexed controlled-`R_Z` by phase gradient adder), arXiv:2605.30455v1,
p. 87, eq. (E7).

For every `b > 0` and every `b`-bit adder `A`, the circuit
`(⊗_j CNOT_{tgt,F_j}) · (|0⟩⟨0|_ctrl ⊗ I + |1⟩⟨1|_ctrl ⊗ A_{a,F}) · (⊗_j CNOT_{tgt,F_j})` — a single
controlled adder and `2b` CNOTs — acts on `|·⟩_a |F_b⟩_F |·⟩_{ctrl,tgt}` as the multiplexed
controlled rotation `MCR_Z` with angles `θ_x = 2πx/2^b`, leaving `|F_b⟩_F` unchanged: on
`|x⟩_a|F_b⟩_F|φ⟩_c` it gives `|x⟩_a|F_b⟩_F ⊗ diag(1, 1, e^{i2πx/2^b}, e^{-i2πx/2^b})_c|φ⟩_c`
for every `x ∈ [0, 2^b)` and every two-qubit `|φ⟩`, eq. (E7). -/
theorem lemma_6 (b : ℕ) (hb : 0 < b)
    (A : Matrix (Fin (2 ^ b) × Fin (2 ^ b)) (Fin (2 ^ b) × Fin (2 ^ b)) ℂ) (hA : IsAdder b A)
    (v : Fin (2 ^ b) × (Bool × Bool) → ℂ) :
    (cnotFanTgt b * ctrlAdder b A * cnotFanTgt b) *ᵥ withF b v =
      withF b (mcrz (gradAngle b) *ᵥ v) := by sorry

end DenserPlanarSC
