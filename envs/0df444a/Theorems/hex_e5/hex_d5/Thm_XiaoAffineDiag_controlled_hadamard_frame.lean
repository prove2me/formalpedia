-- Prove2me | Theorems.hex_e5.hex_d5.Thm_XiaoAffineDiag_controlled_hadamard_frame
-- name    : XiaoAffineDiag.controlled_hadamard_frame
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:44.437775+00:00
-- url     : https://prove2.me/theorems/e5d5f485-0de4-5caa-a7ce-dbe03f0bdcb8
-- title:
--   Controlled-Hadamard frame change — $(I\otimes K^\dagger)\mathrm{CH}(I\otimes K)=T_a^\dagger\mathrm{CS}_{a,d}\mathrm{CNOT}_{a\to d}\in\mathcal{AD}^{(3)}$ and $\bar T^\dagger|\bar+\rangle$
-- statement:
--   With $K=SH$:
--   1. For ancilla control $a$ (qubit 0) and data target $d$ (qubit 1), $(I\otimes K^\dagger)\,\mathrm{CH}_{a,d}\,(I\otimes K)=T_a^\dagger\,\mathrm{CS}_{a,d}\,\mathrm{CNOT}_{a\to d}$, as an operator product with CNOT applied first ($T=U_{3,\{a\}}$, $\mathrm{CS}=U_{2,\{a,d\}}$). This operator lies in $\mathcal{AD}^{(3)}_2$.
--   2. The transformed ideal preparation: the frame change $(K^\dagger)^{\otimes7}$ on the seven data qubits of the Steane code sends the logical $|\bar H\rangle$, the $+1$ eigenvector of the transversal logical $\bar H=H^{\otimes7}$, to $\bar T^\dagger|\bar+\rangle$ up to a global phase. Moreover $\bar T^\dagger|\bar+\rangle=D|\bar+\rangle$ for a third-level diagonal gate $D\in\mathcal D^{(3)}_7$ applied to the stabilizer state $|\bar+\rangle$.
--   3. Pauli errors stay Pauli errors in the new frame: for every qubit $d$ of any register and every Pauli string $P$, $K_d^\dagger PK_d$ is a global phase times a Pauli string.
--
--   Differences from the source:
--   - reading: "the transformed ideal preparation is $\bar T^\dagger|\bar+\rangle$" (logical states, Steane code) → $(K^\dagger)^{\otimes7}|\bar H\rangle=e^{i\theta}\bar T^\dagger|\bar+\rangle$ on the Steane code, and $\bar T^\dagger|\bar+\rangle=D|\bar+\rangle$ with $D\in\mathcal D^{(3)}_7$; reason: the printed states carry logical bars and the example is Steane-code cultivation [11, 46, 47]; there transversal $S$ is the logical $\bar S^\dagger$, so $(K^\dagger)^{\otimes7}$ acts as $\bar H\bar S$ and the printed $\bar T^\dagger$ is right (on one physical qubit $K^\dagger|H\rangle\propto T|+\rangle$ instead)
--   - encoding: control $a$, target $d$ → qubits $0$ and $1$ of a two-qubit register; $T^\dagger_a=U_{3,\{a\}}^\dagger$, $\mathrm{CS}_{a,d}=U_{2,\{a,d\}}$; reason: the identity is one between $4\times4$ matrices
--   - generalization: "Pauli errors stay as Pauli errors in the new frame" → for every Pauli string on any number of qubits and the frame change $K$ on any one qubit; reason: the transversal frame change is the product of single-qubit ones, so the paper's case follows
-- source:
--   Xiao, Hangleiter, Bonilla Ataides, Mehta, Menon, Lukin, Gullans, Efficient fidelity simulation of high-rate magic distillation circuits, arXiv:2610.03605v1, Example 3, p. 5, Eq. (9) and the following sentences

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
import Definitions.hex_25.hex_c8.Def_XiaoAffineDiag_cliffordLevel
import Definitions.hex_a9.hex_64.Def_XiaoAffineDiag_adGroup
import Definitions.hex_a8.hex_40.Def_XiaoAffineDiag_onQubit

open Matrix

namespace XiaoAffineDiag

/-- **Controlled-Hadamard frame change** (arXiv:2610.03605v1, Example 3, p. 5, after Eq. (9)).
With `K = S H`:

1. for ancilla control `a` = qubit `0` and data target `d` = qubit `1`,
   `(I ⊗ K†) CH_{a,d} (I ⊗ K) = T†_a · CS_{a,d} · CNOT_{a→d}` (operator product, `CNOT` applied
   first; `T = U_{3,{a}}`, `CS = U_{2,{a,d}}`), and this operator lies in `AD(3)_2`;
2. the transformed ideal preparation: the frame change `(K†)^{⊗7}` on the seven data qubits of the
   Steane code sends the logical `|H̄⟩` (the `+1` eigenvector of the transversal logical
   `H̄ = H^{⊗7}`) to `T̄^†|+̄⟩` up to a global phase, and `T̄^†|+̄⟩ = D|+̄⟩` for a third-level
   diagonal gate `D ∈ D(3)_7` applied to the stabilizer state `|+̄⟩`;
3. Pauli errors stay Pauli errors in the new frame: for any qubit `d` of any register,
   `K_d† P K_d` is a global phase times a Pauli string for every Pauli string `P`. -/
theorem controlled_hadamard_frame :
    (onQubit (1 : Fin 2) kGate1ᴴ * chGate 0 1 * onQubit (1 : Fin 2) kGate1 =
        (diagGenMat 3 {(0 : Fin 2)})ᴴ * diagGenMat 2 {(0 : Fin 2), 1} * cnotGate 0 1 ∧
      ∃ U ∈ adGroup 2 3, (U : Op 2) =
        (diagGenMat 3 {(0 : Fin 2)})ᴴ * diagGenMat 2 {(0 : Fin 2), 1} * cnotGate 0 1) ∧
    (transversal hadamard1 *ᵥ steaneH = steaneH ∧
      (∃ θ : ℝ, transversal kGate1ᴴ *ᵥ steaneH = Complex.exp (θ * Complex.I) • steaneTdagPlus) ∧
      ∃ D ∈ diagLevel 7 3, (D : Op 7) *ᵥ steanePlus = steaneTdagPlus) ∧
    (∀ (n : ℕ) (d : Fin n) (P : PauliString n), ∃ (ϕ : ℝ) (P' : PauliString n),
      (onQubit d kGate1)ᴴ * pauliMat P * onQubit d kGate1 =
        Complex.exp (ϕ * Complex.I) • pauliMat P') := by sorry

end XiaoAffineDiag
