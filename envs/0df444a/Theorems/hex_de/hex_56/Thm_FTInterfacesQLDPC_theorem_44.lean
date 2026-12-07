-- Prove2me | Theorems.hex_de.hex_56.Thm_FTInterfacesQLDPC_theorem_44
-- name    : FTInterfacesQLDPC.theorem_44
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:55.582985+00:00
-- url     : https://prove2.me/theorems/de56af17-6d23-5953-ad27-e22c2b9b2655
-- title:
--   Theorem 44 — fault-tolerant state preparation with constant qubit overhead
-- statement:
--   There are a threshold $\delta_{\rm th}>0$ and constants $\kappa_1,\kappa_2>0$ such that the following holds. Let $a>0$ and let $q$ be a polynomial. There are $C>0$ and a function $\epsilon$ with $\epsilon(x)\to0$ as $x\to\infty$ such that every state preparation circuit $\Phi$ (no input, $x$ quantum output qubits) working on at most $ax$ qubits and of size $|\Phi|\le q(x)$ has a circuit $\bar\Phi$ with the same input and output systems, working on at most $Cx$ qubits, whose noisy realization under circuit-level stochastic noise with parameter $0<\delta<\delta_{\rm th}$ satisfies, for every choice of the fault channels,
--   $$\|\tilde{\mathcal T}_{\bar\Phi}-\mathcal V\circ\mathcal T_\Phi\|_\diamond\le\epsilon(x)\qquad(182)$$
--   for a local stochastic channel $\mathcal V$ with parameter $(\kappa_1\delta)^{\kappa_2}$ on the $x$ output qubits.
--
--   Any polynomial-size state preparation can therefore be made fault tolerant with only a constant factor more qubits, the output being correct up to weak local stochastic noise.
--
--   Differences from the source:
--   - encoding: O(x) qubits, |Φ| = poly(x), ϵ(x) → 0 → for every a > 0 and polynomial q there are C > 0 and ϵ with ϵ(x) → 0 such that every Φ with x_q ≤ a x and |Φ| ≤ q(x) has a Φ̄ with x_q ≤ C x and the bound ϵ(x); reason: the asymptotic notation quantifies over the family of circuits; δ_th, κ₁, κ₂ come first, as printed
--   - encoding: a state preparation circuit with x qubit output, the same input and output systems → IOCircuit (Fin 0) (Fin x) for both Φ and Φ̄, with the same output labels; reason: no input; the output qubits are labelled 1, …, x
--   - encoding: ‖T̃_Φ̄ − V ∘ T_Φ‖⋄ with V on the x output qubits → the diamond norm of (T̃_Φ̄ ⊗ I_{ℂ¹}) − V ∘ (T_Φ ⊗ I_{ℂ¹}), V local stochastic on x qubits with a trivial reference; reason: tensoring with a one-dimensional system changes nothing
--   - reading: the noisy realization under circuit-level stochastic noise (Def. 11) → the identity holds for every admissible choice of the arbitrary fault channels Z at every location; the right-hand side may depend on that choice; reason: Def. 11: Z is an arbitrary channel and can be different in each location
--   - reading: a finite gate set A with idle, computational-basis initialization and measurement, a universal unitary set (e.g. CNOT, H, T) and classically controlled versions → A = {idle (quantum or classical wire), |0⟩-preparation, Z-measurement, CNOT, H, T, classically controlled CNOT, H, T}; classical processing is built from these gates and is noisy like every location; reason: the paper names CNOT, H, T as its example and does not specify a noiseless classical co-processor (Defs. 10-11 make every location noisy)
--   - encoding: a circuit with n-qubit input and m-qubit output → an IOCircuit: a circuit whose input and output wires are all quantum, with a labelling of them by the named qubit registers; reason: identifying the circuit's wires with the qubits of the blocks is part of specifying the circuit
--   - encoding: noise parameter δ < δ_th → 0 < δ < δ_th; reason: Def. 11 takes δ > 0
-- source:
--   arXiv:2602.16948v2, Theorem 44, p. 62

import Mathlib
import Definitions.hex_e3.hex_74.Def_FTInterfacesQLDPC_Circuits

open Filter Topology

namespace FTInterfacesQLDPC

/-- Theorem 44 (arXiv:2602.16948v2, p. 62), fault-tolerant state preparation with constant qubit
overhead. There are a threshold `δ_th > 0` and constants `κ₁, κ₂ > 0` such that for every qubit
constant `a > 0` and every polynomial `q` (the paper's "`O(x)` qubits" and "`|Φ| = poly(x)`") there
are a constant `C > 0` and an error function `ϵ` with `ϵ(x) → 0` such that: every state preparation
circuit `Φ` (no input, `x` quantum output qubits) working on at most `a x` qubits with size at most
`q(x)` has a circuit `Φ̄` with the same input and output systems, working on at most `C x` qubits,
such that for every `δ < δ_th` and every choice of the fault channels there is a channel `V`, local
stochastic with parameter `(κ₁ δ)^{κ₂}` on the `x` output qubits, with
`‖T̃_{Φ̄} - V ∘ T_Φ‖⋄ ≤ ϵ(x)` (eq. (182)). -/
theorem theorem_44 :
    ∃ δth κ₁ κ₂ : ℝ, 0 < δth ∧ 0 < κ₁ ∧ 0 < κ₂ ∧
      ∀ (a : ℝ) (q : Polynomial ℝ), 0 < a →
      ∃ (C : ℝ) (ϵ : ℕ → ℝ), 0 < C ∧ Tendsto ϵ atTop (𝓝 0) ∧
      ∀ (x : ℕ) (Φ : IOCircuit (Fin 0) (Fin x)),
        (Φ.circ.qubitCount : ℝ) ≤ a * x → (Φ.circ.size : ℝ) ≤ q.eval (x : ℝ) →
      ∃ Φbar : IOCircuit (Fin 0) (Fin x), (Φbar.circ.qubitCount : ℝ) ≤ C * x ∧
        ∀ δ : ℝ, 0 < δ → δ < δth → ∀ Z : Φbar.circ.Faults, Φbar.circ.ValidFaults Z →
        ∃ V : Chan (Qb (Fin x) × Unit) (Qb (Fin x) × Unit),
          IsLocalStochastic1 ((κ₁ * δ) ^ κ₂) V ∧
          diamondNorm (fun ρ => withRef Unit (Φbar.io.noisy δ Z) ρ -
            (V ∘ withRef Unit Φ.io.ideal) ρ) ≤ ϵ x := by sorry

end FTInterfacesQLDPC
