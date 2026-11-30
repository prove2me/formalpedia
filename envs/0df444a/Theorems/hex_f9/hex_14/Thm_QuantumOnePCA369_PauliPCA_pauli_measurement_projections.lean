-- Prove2me | Theorems.hex_f9.hex_14.Thm_QuantumOnePCA369_PauliPCA_pauli_measurement_projections
-- name    : QuantumOnePCA369.PauliPCA.pauli_measurement_projections
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:13:19.428136+00:00
-- url     : https://prove2.me/theorems/f9144eb4-1e74-51be-84d4-1b2f33f0015d
-- title:
--   Pauli measurement: $P_\pm=\frac{I\pm\sigma_{x,z}}2$ are complementary projections and $\mathbb E\,O=\mathrm{tr}(\sigma_{x,z}\rho)$
-- statement:
--   Let $x,z\in\mathbb F_2^n$ and let $\rho$ be any $2^n\times2^n$ matrix. For $y\in\mathbb F_2$ put
--
--   $$P_y=\frac{I+(-1)^y\sigma_{x,z}}{2}.$$
--
--   Then
--
--   1. each $P_y$ is an orthogonal projection: $P_y^2=P_y=P_y^\dagger$;
--   2. $P_0+P_1=I$;
--   3. $\sum_{y\in\mathbb F_2}(-1)^y\,\mathrm{tr}(P_y\rho)=\mathrm{tr}(\sigma_{x,z}\rho)$.
--
--   So measuring the observable $\sigma_{x,z}$ is the two-outcome projective measurement $\{P_0,P_1\}$, and the $\pm1$ outcome $O=(-1)^y$ has expectation $\mathbb E\,O=\mathrm{tr}(\sigma_{x,z}\rho)$ when $\rho$ is a state. This is the measurement step of Algorithm 3, line 12. It gives the conditional mean $\mathbb E[\hat\rho\,|\,A,c]=\sum_x\mathrm{tr}(|s\rangle\langle s|\otimes\sigma_{x,Ax+c}\,\rho)\,\pi_s(x)$ used in Lemmas 3.5 and 3.6.
--
--   **Formalization Note** $\sigma_{x,z}$ is `pauli x z` and $(-1)^y$ is `sgn y`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), §2 (p. 6): "the rank-1 spectral projections may be written $\bigotimes_j\big(\frac{I+(-1)^{y_j}\sigma_j}{2}\big)$"; Algorithm 3, line 12 (p. 10): "Measure final $n-\ell$ qubits in $\sigma_{x,A_rx+c_r}$ basis; observe $O^{(r,x,j)}\in\{\pm1\}$"; proof of Lemma 3.6 (p. 10): "$\mathbb E[\hat\rho|A,c]=\sum_x\mathrm{tr}(|s\rangle\langle s|\otimes\sigma_{x,Ax+c}\rho)\pi_s(x)$".

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem pauli_measurement_projections :
    ∀ {n : ℕ} (x z : Bits n) (ρ : Matrix (Bits n) (Bits n) ℂ), (∀ y : ZMod 2, ((1 / 2 : ℂ) • (1 + sgn y • pauli x z)) * ((1 / 2 : ℂ) • (1 + sgn y • pauli x z)) = (1 / 2 : ℂ) • (1 + sgn y • pauli x z) ∧ ((1 / 2 : ℂ) • (1 + sgn y • pauli x z))ᴴ = (1 / 2 : ℂ) • (1 + sgn y • pauli x z)) ∧ (∑ y : ZMod 2, (1 / 2 : ℂ) • (1 + sgn y • pauli x z)) = 1 ∧ (∑ y : ZMod 2, sgn y * (((1 / 2 : ℂ) • (1 + sgn y • pauli x z)) * ρ).trace) = (pauli x z * ρ).trace := by sorry

end QuantumOnePCA369.PauliPCA
