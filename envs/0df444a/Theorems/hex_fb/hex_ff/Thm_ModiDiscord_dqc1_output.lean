-- Prove2me | Theorems.hex_fb.hex_ff.Thm_ModiDiscord_dqc1_output
-- name    : ModiDiscord.dqc1_output
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:46:42.926836+00:00
-- url     : https://prove2.me/theorems/fbff91d3-3bfd-5dbe-97e9-2856914a5de5
-- title:
--   Sec. VI.B.1, Eqs. (112)-(114) — DQC1 output: $\mathrm{tr}(\sigma_{x,y}\rho_f)=\alpha\,(\mathrm{Re},\mathrm{Im})\,\mathrm{tr}U/2^n$, and $\Omega_f$, $\rho_f$ at $\alpha=1$
-- statement:
--   For an $n$-qubit unitary $U$ and $0<\alpha\le1$, with control state $\frac{1-\alpha}2\mathbb 1+\alpha|0\rangle\langle0|$, $\Omega_f=CU(H\otimes\mathbb 1)(\rho\otimes\mathbb 1/2^n)(H\otimes\mathbb 1)^\dagger CU^\dagger$ and $\rho_f=\mathrm{tr}_T\Omega_f$:
--   $\mathrm{tr}(\sigma_x\rho_f)=\frac{\alpha}{2^n}\mathrm{Re}[\mathrm{tr}U]$ and $\mathrm{tr}(\sigma_y\rho_f)=\frac\alpha{2^n}\mathrm{Im}[\mathrm{tr}U]$ (114); and for $\alpha=1$,
--   $\Omega_f=\frac12(\mathbb 1\otimes\frac{\mathbb 1}{2^n}+|0\rangle\langle1|\otimes\frac{U^\dagger}{2^n}+|1\rangle\langle0|\otimes\frac U{2^n})$ (112) and $\rho_f=\frac12\begin{pmatrix}1&\mathrm{tr}(U^\dagger)/2^n\\\mathrm{tr}(U)/2^n&1\end{pmatrix}$ (113).
--
--   Differences from the source:
--   - encoding: an n-qubit unitary → n : ℕ arbitrary, target register Fin n → Fin 2; reason: n = 0 (U a phase) is included and the identities hold there; every n ≥ 1 is the source's case
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. VI.B.1, Eqs. (112)-(114), p. 37

import Definitions.hex_27.hex_ed.Def_ModiDiscord_DQC1

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **The DQC1 output, Eqs. (112)-(114)** (Modi et al., arXiv:1112.6238v3, Sec. VI.B.1, p. 37). For an
`n`-qubit unitary `U` and the control state `ρ = (1 − α)/2 · 𝟙 + α|0⟩⟨0|`, `0 < α ≤ 1`, let
`Ω_f = CU (H ⊗ 𝟙)(ρ ⊗ 𝟙/2ⁿ)(H ⊗ 𝟙)† CU†` and `ρ_f = tr_T Ω_f`. Then
`tr(σ_x ρ_f) = α Re tr(U)/2ⁿ` and `tr(σ_y ρ_f) = α Im tr(U)/2ⁿ` (114); for `α = 1`,
`Ω_f = ½ (𝟙 ⊗ 𝟙/2ⁿ + |0⟩⟨1| ⊗ U†/2ⁿ + |1⟩⟨0| ⊗ U/2ⁿ)` (112) and
`ρ_f = ½ [[1, tr(U†)/2ⁿ], [tr(U)/2ⁿ, 1]]` (113). -/
theorem dqc1_output (n : ℕ) (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) (α : ℝ) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    Matrix.trace (pauliX * QAlgorithms.traceRight (dqc1Output α U)) =
        ((α * (Matrix.trace U).re / 2 ^ n : ℝ) : ℂ) ∧
    Matrix.trace (pauliY * QAlgorithms.traceRight (dqc1Output α U)) =
        ((α * (Matrix.trace U).im / 2 ^ n : ℝ) : ℂ) ∧
    dqc1Output 1 U = (1 / 2 : ℂ) •
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (((2 : ℂ) ^ n)⁻¹ •
            (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)) +
          Matrix.single 0 1 1 ⊗ₖ (((2 : ℂ) ^ n)⁻¹ • Uᴴ) +
          Matrix.single 1 0 1 ⊗ₖ (((2 : ℂ) ^ n)⁻¹ • U)) ∧
    QAlgorithms.traceRight (dqc1Output 1 U) = (1 / 2 : ℂ) •
        !![1, Matrix.trace Uᴴ / 2 ^ n; Matrix.trace U / 2 ^ n, 1] := by sorry

end ModiDiscord
