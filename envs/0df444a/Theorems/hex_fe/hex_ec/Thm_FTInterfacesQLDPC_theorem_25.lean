-- Prove2me | Theorems.hex_fe.hex_ec.Thm_FTInterfacesQLDPC_theorem_25
-- name    : FTInterfacesQLDPC.theorem_25
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:00.000095+00:00
-- url     : https://prove2.me/theorems/feecd0c8-e285-501c-aef1-38475f02deca
-- title:
--   Theorem 25 — fault-tolerant decoding interface for QLDPC codes with constant qubit overhead
-- statement:
--   Assume the standing assumptions of Section 4: a family of CSS QLDPC codes $C_r$ with eqs. (44)–(46), an efficient classical decoder, and fault-tolerant error correction according to Definition 23. There are a polynomial $p$, a constant $\mu>0$, a threshold $\delta_{\rm th}>0$, qubit overhead constants $\theta,\theta'>0$ and error rate constants $\kappa_1,\kappa_2>0$ such that the following holds.
--
--   For all $r,h\ge1$, every $0<\delta<\delta_{\rm th}$, every reference $R$ and every channel $\mathcal N$ on $h$ blocks of $C_r$ and $R$ with stabilizer-reduced weight $|\mathcal N|_{\rm red}\le\mu n_r$ on each block, there is a circuit $\Xi^{[h]}_r$ with $n_rh$-qubit input and $m_rh$-qubit output, working on fewer than $\theta p(m_r)m_r+\theta'm_rh$ qubits, such that for every choice of the fault channels of circuit-level stochastic noise with parameter $\delta$
--   $$(\tilde{\mathcal T}_{\Xi^{[h]}_r}\otimes\mathcal I[R])\circ\mathcal N\circ(\mathcal E_r^{\otimes h}\otimes\mathcal I[R])=\mathcal V'\qquad(55)$$
--   is a local stochastic channel with parameter $(\kappa_1\delta)^{\kappa_2}$ with respect to the $m_rh$ output qubits. In particular, if $h\ge p(m_r)$, $\Xi^{[h]}_r$ works on fewer than $(\theta+\theta')m_rh$ qubits, so the qubit overhead is the constant $\theta+\theta'$.
--
--   The interface maps logical information stored in $h$ blocks of a QLDPC code to bare qubits, up to weak local stochastic noise, with constant qubit overhead; it is the decoding half of fault-tolerant input/output for constant-overhead schemes.
--
--   Differences from the source:
--   - reading: E_r^{⊗h} with the gauge state η suppressed (eq. (49), arbitrary η) → a gauge state η_i for every block, the statement holds for all of them (quantified after the circuit wherever the statement has one); reason: eq. (49) leaves η arbitrary and the paper drops it from the notation; the proofs compose blocks encoded with different gauge states
--   - reading: the noisy realization under circuit-level stochastic noise (Def. 11) → the identity holds for every admissible choice of the arbitrary fault channels Z at every location; the right-hand side may depend on that choice; reason: Def. 11: Z is an arbitrary channel and can be different in each location
--   - reading: a finite gate set A with idle, computational-basis initialization and measurement, a universal unitary set (e.g. CNOT, H, T) and classically controlled versions → A = {idle (quantum or classical wire), |0⟩-preparation, Z-measurement, CNOT, H, T, classically controlled CNOT, H, T}; classical processing is built from these gates and is noisy like every location; reason: the paper names CNOT, H, T as its example and does not specify a noiseless classical co-processor (Defs. 10-11 make every location noisy)
--   - generalization: an efficient (polynomial-time) classical decoder → decoders computed by Boolean circuits over {AND, XOR, NOT, 1} of size at most A n_r^k + A; reason: a polynomial-time decoder has polynomial-size circuits, so the Lean hypothesis is implied by the paper's and the statement covers more; the construction only needs the decoding as a poly-size circuit
--   - reading: the decoder outputs a valid correction (residual equivalent to the identity) → the residual error commutes with the checks and acts trivially on the protected logical qubits (a stabilizer times a gauge operator); reason: Section 3.1 uses the subsystem code C_r with distance (46), so only the protected logical qubits must be restored
--   - reading: d_min^{(r)}, the minimum distance of the subsystem code → every Pauli commuting with the checks and acting non-trivially on the protected logical qubits has weight ≥ β n_r (dressed distance); reason: the paper does not define the subsystem distance beyond eq. (9); this is the standard notion and equals eq. (9) without gauge qubits
--   - encoding: r, h ∈ ℕ → r ≥ 1, h ≥ 1; reason: codes are indexed from r = 1 and an interface acts on at least one block
--   - encoding: a circuit with n-qubit input and m-qubit output → an IOCircuit: a circuit whose input and output wires are all quantum, with a labelling of them by the named qubit registers; reason: identifying the circuit's wires with the qubits of the blocks is part of specifying the circuit
--   - encoding: noise parameter δ < δ_th → 0 < δ < δ_th; reason: Def. 11 takes δ > 0
--   - encoding: a reference system R → any finite-dimensional R (a finite type indexing a basis); reason: all systems in the paper are finite-dimensional
--   - encoding: V′ is a local stochastic channel with (55) as an equality V′ = LHS → the left-hand side of (55) is local stochastic with parameter (κ₁δ)^{κ₂} w.r.t. the m_r h output qubits; reason: eq. (55) defines V′ as the left-hand side
-- source:
--   arXiv:2602.16948v2, Theorem 25, p. 23

import Mathlib
import Definitions.hex_27.hex_50.Def_FTInterfacesQLDPC_Setting

namespace FTInterfacesQLDPC

/-- Theorem 25 (arXiv:2602.16948v2, p. 23), fault-tolerant decoding interface with constant qubit
overhead. Under the standing assumptions of Section 4 (a CSS QLDPC family with eqs. (44)–(46), an
efficient classical decoder, fault-tolerant error correction according to Definition 23) there are
a polynomial `p`, constants `μ > 0`, `δ_th > 0`, `θ, θ' > 0` and `κ₁, κ₂ > 0` such that: for all
`r, h ≥ 1`, every `δ < δ_th`, every reference `R` and every channel `N` on `h`
blocks of `C_r` and `R` with `|N|_red ≤ μ n_r` on each block, there is a circuit `Ξ^{[h]}_r` with
`n_r h`-qubit input and `m_r h`-qubit output, on fewer than `θ p(m_r) m_r + θ' m_r h` qubits, such that
for all gauge states of the input blocks and every choice of the fault channels of circuit-level stochastic noise with parameter `δ`,
`(T̃_Ξ ⊗ I[R]) ∘ N ∘ (E_r^{⊗h} ⊗ I[R])` is a local stochastic channel with parameter `(κ₁ δ)^{κ₂}`
with respect to the `m_r h` output qubits (eq. (55)). In particular, if `h ≥ p(m_r)`, `Ξ^{[h]}_r`
works on fewer than `(θ + θ') m_r h` qubits. -/
theorem theorem_25 (S : Setting) (hS : S.Holds) :
    ∃ (p : Polynomial ℝ) (μ δth θ θ' κ₁ κ₂ : ℝ),
      0 < μ ∧ 0 < δth ∧ 0 < θ ∧ 0 < θ' ∧ 0 < κ₁ ∧ 0 < κ₂ ∧
      ∀ r h : ℕ, 1 ≤ r → 1 ≤ h → ∀ δ : ℝ, 0 < δ → δ < δth →
      ∀ (R : Type) [Fintype R] [DecidableEq R]
        (N : Chan (Qb (Fin h × Fin (S.fam.n r)) × R) (Qb (Fin h × Fin (S.fam.n r)) × R)),
        IsChannel N → UnifRedWeightLE (S.fam.code r) (μ * S.fam.n r) N →
      ∃ Ξ : IOCircuit (Fin h × Fin (S.fam.n r)) (Fin h × Fin (S.fam.m r)),
        (Ξ.circ.qubitCount : ℝ) <
          θ * p.eval (S.fam.m r : ℝ) * S.fam.m r + θ' * S.fam.m r * h ∧
        (p.eval (S.fam.m r : ℝ) ≤ h →
          (Ξ.circ.qubitCount : ℝ) < (θ + θ') * S.fam.m r * h) ∧
        ∀ η : GaugeStates (S.fam.code r) (Fin h), η.Valid →
        ∀ Z : Ξ.circ.Faults, Ξ.circ.ValidFaults Z →
          IsLocalStochastic1 ((κ₁ * δ) ^ κ₂)
            (withRef R (Ξ.io.noisy δ Z) ∘ N ∘ withRef R (encBlocks (S.fam.code r) η)) := by sorry

end FTInterfacesQLDPC
