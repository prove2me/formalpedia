-- Prove2me | Theorems.hex_df.hex_d0.Thm_QuantumOnePCA369_PauliPCA_uncorrelated_sum_variance
-- name    : QuantumOnePCA369.PauliPCA.uncorrelated_sum_variance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:46:38.295136+00:00
-- url     : https://prove2.me/theorems/dfd0fe76-041d-5187-af76-11f774fbb799
-- title:
--   Variance of a sum of pairwise-uncorrelated random matrices (proof of Lemma 3.6)
-- statement:
--   Let $\Omega$ and $\iota$ be finite sets, let $p$ be a probability distribution on $\Omega$ ($\sum_\omega p_\omega=1$), and for each $x\in\iota$ let $F_x:\Omega\to\mathbb C^{d\times d}$ be a random matrix with mean $m_x=\sum_\omega p_\omega F_x(\omega)$. Suppose the family is pairwise uncorrelated:
--
--   $$\mathbb E[F_xF_y]=\sum_\omega p_\omega F_x(\omega)F_y(\omega)=m_xm_y\qquad(x\ne y).$$
--
--   Then the second central moment of the sum is the sum of the second central moments:
--
--   $$\mathbb E\Bigl[\Bigl(\sum_x(F_x-m_x)\Bigr)^2\Bigr]=\sum_x\mathbb E\bigl[(F_x-m_x)^2\bigr].$$
--
--   In the proof of Lemma 3.6, $\omega=(A,c)$ is the random affine map of a round and $F_x=\operatorname{tr}((|s\rangle\langle s|\otimes\sigma_{x,Ax+c})\rho)\,\pi_s(x)$. Pairwise independence of the strings $Ax+c$ makes the family uncorrelated (see `affine_uncorrelated`), so the Pauli-sampling variance splits over $x$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.6 (p. 11): "For the second term, we note that the strings $\{Ax+c\}_{x\in\mathbb F_2^{n-\ell}}$ are pairwise independent. $\mathbb E[(\mathbb E[\hat\rho\mid A,c]-\mathbb E[\hat\rho])^2]=\sum_x\mathbb E\bigl(\operatorname{tr}(|s\rangle\langle s|\otimes\sigma_{x,Ax+c}\rho)\pi_s(x)-\mathbb E[\operatorname{tr}(|s\rangle\langle s|\otimes\sigma_{x,Ax+c}\rho)\pi_s(x)]\bigr)^2$."

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem uncorrelated_sum_variance :
    ∀ {d : ℕ} {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] (p : Ω → ℝ), ∑ ω, p ω = 1 → ∀ (F : ι → Ω → Matrix (Fin d) (Fin d) ℂ), (∀ x y, x ≠ y → ∑ ω, p ω • (F x ω * F y ω) = (∑ ω, p ω • F x ω) * (∑ ω, p ω • F y ω)) → ∑ ω, p ω • ((∑ x, (F x ω - ∑ ω', p ω' • F x ω')) * (∑ y, (F y ω - ∑ ω', p ω' • F y ω'))) = ∑ x, ∑ ω, p ω • ((F x ω - ∑ ω', p ω' • F x ω') * (F x ω - ∑ ω', p ω' • F x ω')) := by sorry

end QuantumOnePCA369.PauliPCA
