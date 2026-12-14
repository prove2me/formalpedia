-- Prove2me | Theorems.hex_fc.hex_ff.Thm_QDriftCompiler_fig_3ii
-- name    : QDriftCompiler.fig_3ii
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:22.513007+00:00
-- url     : https://prove2.me/theorems/fcffe81c-e783-5673-82df-ea9d291942b7
-- title:
--   Fig. 3(ii) — controlled-$e^{i\tau H_j}$ from two $H_j$ rotations and controlled-$Q_j$, controlled-$Q_j^\dagger$
-- statement:
--   Let $H,Q\in\mathbb C^{d\times d}$ with $H$ Hermitian, $HQ=-QH$ and $QQ^\dagger=I$, and $C(Q)=|0\rangle\langle0|\otimes1+|1\rangle\langle1|\otimes Q$ on $\mathbb C^2\otimes\mathbb C^d$ (control first). For every real $\tau$: $C(Q^\dagger)\,(1\otimes e^{-i\tau H/2})\,C(Q)\,(1\otimes e^{i\tau H/2})=|0\rangle\langle0|\otimes1+|1\rangle\langle1|\otimes e^{i\tau H}$, i.e. the circuit $e^{i\tau H/2}$, controlled-$Q$, $e^{-i\tau H/2}$, controlled-$Q^\dagger$ implements controlled-$e^{i\tau H}$.
--
--   Differences from the source:
--   - reading: circuit diagram (gates left to right, control on the top wire, target register of several wires) → matrix product with the first gate rightmost, control as the first tensor factor, target ℂ^d; reason: a circuit applies its gates left to right, so the operator is their product in reverse order
--   - generalization: H_j a normalised Hamiltonian term (‖H_j‖ = 1, p. 2) → any Hermitian H, no norm condition; reason: the identity uses only HQ = −QH and QQ† = I; normalised terms are a special case
--   - generalization: system ℂ^d with d ≥ 1 (pp. 2, 5) → any d : ℕ (d = 0 allowed); reason: at d = 0 every operator space is zero and the statement holds trivially; every d ≥ 1 is a source instance, so it specializes to the source
-- source:
--   arXiv:1811.08017v2, Fig. 3(ii) (p. 8)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal

noncomputable section

namespace QDriftCompiler

open QAlgorithms

/-- arXiv:1811.08017v2, Fig. 3(ii) (p. 8): if `H_j Q_j = −Q_j H_j` and `Q_j Q_j† = I`, the circuit
`e^{iτH_j/2}` (target), controlled-`Q_j`, `e^{−iτH_j/2}` (target), controlled-`Q_j†` implements
controlled-`e^{iτH_j}`:
`C(Q_j†) · (1 ⊗ e^{−iτH_j/2}) · C(Q_j) · (1 ⊗ e^{iτH_j/2}) = |0⟩⟨0| ⊗ 1 + |1⟩⟨1| ⊗ e^{iτH_j}`,
`C(Q) = |0⟩⟨0| ⊗ 1 + |1⟩⟨1| ⊗ Q`, for every real `τ`. -/
theorem fig_3ii {d : ℕ} (H Q : Op d) (hH : H.IsHermitian) (hHQ : H * Q = -(Q * H))
    (hQ : Q * Qᴴ = 1) (τ : ℝ) :
    controlled Qᴴ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          NormedSpace.exp ((-((τ / 2 : ℝ) : ℂ) * Complex.I) • H)) *
        controlled Q * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          NormedSpace.exp ((((τ / 2 : ℝ) : ℂ) * Complex.I) • H)) =
      controlled (NormedSpace.exp (((τ : ℂ) * Complex.I) • H)) := by sorry

end QDriftCompiler
