-- Prove2me | Theorems.hex_ec.hex_a6.Thm_IndistCorr_eq_35_fermion_wootters
-- name    : IndistCorr.eq_35_fermion_wootters
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:56.354479+00:00
-- url     : https://prove2.me/theorems/eca65814-bdae-5339-a041-7e31114a5d93
-- title:
--   Eq. (35): Wootters' formula for two fermions in $\mathbb C^4$, $C(\rho)=\max\{0,\lambda_1-\lambda_2-\dots-\lambda_6\}$ (corrected: eigenvalues, not singular values)
-- statement:
--   For every mixed state $\rho$ of two fermions sharing a four-dimensional single-particle space (a density matrix on the six-dimensional space $A(\mathbb C^4\otimes\mathbb C^4)$), the convex-roof correlation measure (33) built on the fermionic concurrence (16),
--   $$C(\rho)=\inf_{\rho=\sum_ip_i|\varphi_i\rangle\langle\varphi_i|}\sum_ip_i|\langle\tilde\varphi_i|\varphi_i\rangle|,$$
--   equals
--   $$C_F(\rho)=\max\{0,\lambda_1-\lambda_2-\lambda_3-\lambda_4-\lambda_5-\lambda_6\},\qquad(35)$$
--   where $\lambda_1\ge\dots\ge\lambda_6$ are the square roots of the eigenvalues of $\rho\tilde\rho$, $\tilde\rho=D\rho D^{-1}$, $D=-U_{ph}K$.
--
--   Differences from the source:
--   - correction: λᵢ = square roots of the "singular values" of ρρ̃ → square roots of the eigenvalues (characteristic-polynomial roots) of ρρ̃; reason: the page says these values "can readily be shown to be always real and non-negative" and takes the formula over from Wootters' (34), whose λᵢ are eigenvalue square roots; singular values of the non-normal ρρ̃ differ in general (planning check, source_audit evidence on p. 16)
--   - encoding: A(ℂ⁴⊗ℂ⁴), its states and D = −U_ph K → 6×6 matrices in the orthonormal basis f†ᵢf†ⱼ|0⟩ (i < j, lexicographic); D = fermDualMat·K computed from the dual (15); reason: coordinates in a fixed orthonormal basis; the dual (15) is the paper's definition of D (p. 13)
--   - encoding: real non-negative eigenvalues of ρρ̃ → Real.sqrt of the real part of each root; reason: the eigenvalues are real and non-negative (p. 16), so taking the real part changes nothing
--   - encoding: inf over decompositions ρ = Σ pᵢ|φᵢ⟩⟨φᵢ| (33) → sInf over finite decompositions with pᵢ > 0, Σpᵢ = 1, normalized φᵢ; reason: the same set; nonempty (spectral decomposition) and bounded below by 0
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Eq. (35), p. 16 (PDF 16)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_d3.hex_de.Def_IndistCorr_TwoBody

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Eq. (35)** (arXiv:quant-ph/0203060v1, p. 16). For every mixed state `ρ` of two fermions with a
four-dimensional single-particle space (a density matrix on the six-dimensional space
`A(ℂ⁴⊗ℂ⁴)`, in the coordinates `fermBasis`), the convex roof (33) of the fermionic concurrence (16)
equals `max{0, λ₁ − λ₂ − … − λ₆}`, where `λ₁ ≥ … ≥ λ₆` are the square roots of the eigenvalues of
`ρρ̃`, `ρ̃ = DρD⁻¹`, `D = −U_ph K`. -/
theorem eq_35_fermion_wootters (ρ : Matrix (Fin 6) (Fin 6) ℂ) (hρ : IsDensity ρ) :
    convexRoof fermConcurrence ρ =
      woottersValue (woottersLambdas (ρ * dualConj fermDualMat ρ)) := by sorry

end IndistCorr
