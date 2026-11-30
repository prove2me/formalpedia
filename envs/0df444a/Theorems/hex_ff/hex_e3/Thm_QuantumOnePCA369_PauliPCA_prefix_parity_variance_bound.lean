-- Prove2me | Theorems.hex_ff.hex_e3.Thm_QuantumOnePCA369_PauliPCA_prefix_parity_variance_bound
-- name    : QuantumOnePCA369.PauliPCA.prefix_parity_variance_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:02:49.280417+00:00
-- url     : https://prove2.me/theorems/ffe35e51-5f9a-5a61-acf9-d68dde4c2c73
-- title:
--   $\mathbb E[(\mathbf 1\{s\}O-\mathrm{tr}(|s\rangle\langle s|\otimes\sigma\rho))^2]\le\mathrm{tr}(|s\rangle\langle s|\otimes I\rho)$
-- statement:
--   Let $\rho$ be an $n$-qubit density matrix, $\ell+m=n$, $s\in\mathbb F_2^\ell$, and let $x,z\in\mathbb F_2^n$ vanish on the first $\ell$ coordinates. Measure the first $\ell$ qubits in the computational basis, and the remaining qubits qubit-wise in the bases of $\sigma_{x,z}$ ($Z$ on identity sites). Let $Y$ be the outcome string with Born distribution $p(y)=\mathrm{Re}\,\mathrm{tr}(\rho P_y)$, and set
--
--   $$F=\mathbf 1\{Y_{1..\ell}=s\}\,O(Y),\qquad O(Y)=(-1)^{\sum_{j:(x_j,z_j)\ne(0,0)}Y_j}\in\{\pm1\}.$$
--
--   Then, with $\mu=\mathrm{Re}\,\mathrm{tr}\big(\rho(|s\rangle\langle s|\otimes I)\sigma_{x,z}\big)=\mathbb EF$,
--
--   $$\mathbb E\big[(F-\mu)^2\big]=\sum_yp(y)\big(\mathbf 1\{y_{1..\ell}=s\}O(y)-\mu\big)^2\le\mathrm{tr}\big((|s\rangle\langle s|\otimes I)\rho\big).$$
--
--   This is the per-measurement variance bound in the proof of Lemma 3.6. The variance of a single $\pm1$ outcome restricted to prefix $s$ is at most the probability of observing $s$. It holds because the variance is at most the second moment, and $F^2=\mathbf 1\{Y_{1..\ell}=s\}$.
--
--   **Formalization Note** The right-hand side is the platform's `prefixMass ℓ m ρ s`. The proof uses the platform theorems `pauli_born_distribution`, `prefix_born_marginal` and `prefix_parity_first_moment`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.6 (p. 11): "$\frac1{2^\ell}\sum_x\mathbb E\big[\big(\mathbf 1\{s^{(r,x,j)}=s\}O^{(r,x,j)}-\mathrm{tr}(|s\rangle\langle s|\otimes\sigma_{x,Ax+c}\rho)\big)^2\big|A,c\big]\pi_s(x)^2\preceq\frac1{2^\ell}\sum_x\mathrm{tr}(|s\rangle\langle s|\otimes I\rho)\pi_s(x)^2$"; the scalar bound used for each fixed $x$ is $\mathbb E[(\mathbf 1\{s\}O-\mathrm{tr}(|s\rangle\langle s|\otimes\sigma\rho))^2]\le\mathrm{tr}(|s\rangle\langle s|\otimes I\rho)$.

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem prefix_parity_variance_bound :
    ∀ {n ℓ m : ℕ}, ℓ + m = n → ∀ (x z : Bits n) (ρ : Matrix (Bits n) (Bits n) ℂ) (s : Bits ℓ), IsDensity ρ → (∀ j : Fin n, j.val < ℓ → x j = 0 ∧ z j = 0) → ∑ y : Bits n, bornProb ρ (fun j => if x j = 0 then PauliBasis.Z else if z j = 0 then PauliBasis.X else PauliBasis.Y) y * ((if prefixBits ℓ y = s then (1 : ℝ) else 0) * (sgn (∑ j ∈ Finset.univ.filter (fun j => x j ≠ 0 ∨ z j ≠ 0), y j)).re - (Matrix.trace (ρ * (Matrix.diagonal (fun a : Bits n => if prefixBits ℓ a = s then (1 : ℂ) else 0) * pauli x z))).re) ^ 2 ≤ prefixMass ℓ m ρ s := by sorry

end QuantumOnePCA369.PauliPCA
