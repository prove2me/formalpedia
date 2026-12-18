-- Prove2me | Theorems.hex_ea.hex_9e.Thm_CoupledLayerCodes_chamon_coupled_layer
-- name    : CoupledLayerCodes.chamon_coupled_layer
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:31.759817+00:00
-- url     : https://prove2.me/theorems/ea9eb29f-c6cb-531c-b7d5-cfe651dbe163
-- title:
--   Three periodic repetition codes give the Chamon code by the coupled-layer construction
-- statement:
--   Take all three classical codes to be the periodic repetition code of length $L_i\ge2$ (bits and checks on the vertices and edges of a cycle). The first step gives the Wen plaquette (XYYX surface) code $\langle t_{q_1c_2},t_{c_1q_2}\rangle$ (9); $\Gamma_z$ (Wen plaquettes ↦ single $Z$, single-$Z$ excitations ↦ four charges $XXYY$) preserves the commutation relations; and the coupled-layer construction, with qubits placed on the vertices and plaquette centres of the cubic lattice (the FCC lattice, in doubled coordinates), yields four families of terms $h_{q_1q_2c_3}$, $h_{c_1c_2c_3}$, $h_{q_1c_2q_3}$, $h_{c_1q_2q_3}$ that are exactly the Chamon stabilizers — $X$ on the two neighbours along $x$, $Y$ along $y$, $Z$ along $z$ — centred at the edge midpoints and cube centres. They generate the stabilizer group of the Chamon code (the XYZ product of three repetition codes).
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - reading: repetition codes on "a 1D lattice", lattice size and boundary not stated → periodic repetition codes (cycles) of lengths L₁, L₂, L₃ ≥ 2; reason: a finite code is needed for the XYZ product; excluded: length 1, where the check c ∋ c, c+1 has a repeated bit
--   - reading: the Chamon stabilizers and the condensation terms are only drawn (p. 16) → the Chamon stabilizer at a site s is X on s ± e_x, Y on s ± e_y, Z on s ± e_z on the doubled lattice; transcribed from the page image; reason: the paper identifies the Chamon code with the XYZ product of three repetition codes (p. 14), whose stabilizers have this form
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Chamon code as a coupled-layer code (Sec. IV A 1), p. 16

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ca.hex_3b.Def_CoupledLayerCodes_CoupledLayer

namespace CoupledLayerCodes

/-- **The Chamon code as a coupled-layer code** (arXiv:2608.10069v1, Sec. IV A 1, pp. 16–17).
With all three classical codes the periodic repetition code of length `L_i ≥ 2` (bits and checks
on the vertices and edges of a cycle), the first step is the Wen plaquette (XYYX surface) code
`⟨t_{q₁c₂}, t_{c₁q₂}⟩` (9), `Γ_z` preserves the commutation relations, and the coupled-layer
construction yields four families of terms which, with the qubits placed on the vertices and
plaquette centres of the cubic lattice (the FCC lattice, doubled coordinates), are exactly the
Chamon stabilizers `X X Y Y Z Z` (along x, y, z) centred at the edge midpoints and cube centres:
the stabilizers of the Chamon code (the XYZ product of three repetition codes). -/
theorem chamon_coupled_layer (L1 L2 L3 : ℕ) [NeZero L1] [NeZero L2] [NeZero L3]
    (h1 : 2 ≤ L1) (h2 : 2 ≤ L2) (h3 : 2 ≤ L3) :
    IsCommPreserving (xyzAlgGens (repCheck L1) (repCheck L2))
      (xyzGammaZ (repCheck L1) (repCheck L2)) ∧
    Function.Injective (chamonQubitMap L1 L2 L3) ∧
    Set.range (chamonQubitMap L1 L2 L3) =
      {s | Even (s.1.val % 2 + s.2.1.val % 2 + s.2.2.val % 2)} ∧
    Function.Injective (chamonCheckMap L1 L2 L3) ∧
    Set.range (chamonCheckMap L1 L2 L3) =
      {s | Odd (s.1.val % 2 + s.2.1.val % 2 + s.2.2.val % 2)} ∧
    (∀ x, relabel (chamonQubitMap L1 L2 L3)
        (xyzStab (repCheck L1) (repCheck L2) (repCheck L3) x) =
      chamonStab L1 L2 L3 (chamonCheckMap L1 L2 L3 x)) ∧
    Submodule.map
        (relabelL (chamonQubitMap L1 L2 L3 ∘
          xyzQubitMap (repCheck L1) (repCheck L2) (repCheck L3)))
        (xyzCL (repCheck L1) (repCheck L2) (repCheck L3)).group =
      Submodule.span (ZMod 2)
        {P | ∃ s : ChamonSite L1 L2 L3,
          Odd (s.1.val % 2 + s.2.1.val % 2 + s.2.2.val % 2) ∧ P = chamonStab L1 L2 L3 s} := by sorry

end CoupledLayerCodes
