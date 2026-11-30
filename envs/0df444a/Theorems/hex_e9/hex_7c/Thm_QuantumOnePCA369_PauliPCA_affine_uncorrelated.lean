-- Prove2me | Theorems.hex_e9.hex_7c.Thm_QuantumOnePCA369_PauliPCA_affine_uncorrelated
-- name    : QuantumOnePCA369.PauliPCA.affine_uncorrelated
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:46:35.523643+00:00
-- url     : https://prove2.me/theorems/e97c324b-8c4b-5c4e-957e-4be73512a0b5
-- title:
--   $\mathbb E[f(Ax+c)g(Ax'+c)]=\mathbb Ef\cdot\mathbb Eg$ for $x\ne x'$ (proof of Lemma 3.6)
-- statement:
--   Let $m\ge0$ and let $(A,c)$ range over pairs of a symmetric matrix $A\in\mathrm{Sym}_m(\mathbb F_2)$ and a vector $c\in\mathbb F_2^m$. For distinct $x\ne x'\in\mathbb F_2^m$ and any matrix-valued functions $f,g:\mathbb F_2^m\to\mathbb C^{d\times d}$,
--
--   $$2^m\sum_{(A,c)}f(Ax+c)\,g(Ax'+c)=|\mathrm{Sym}_m(\mathbb F_2)|\Bigl(\sum_uf(u)\Bigr)\Bigl(\sum_vg(v)\Bigr).$$
--
--   Equivalently, with $(A,c)$ uniform,
--
--   $$\mathbb E[f(Ax+c)\,g(Ax'+c)]=\mathbb E[f(U)]\,\mathbb E[g(V)]$$
--
--   for independent uniform $U,V$: the strings $Ax+c$ and $Ax'+c$ are pairwise independent and uniform. This is the decorrelation used in the proof of Lemma 3.6 to split the variance of the Pauli-sampling term over $x$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.6 (p. 11): "For the second term, we note that the strings $\{Ax+c\}_{x\in\mathbb F_2^{n-\ell}}$ are pairwise independent. $\mathbb E[(\mathbb E[\hat\rho\mid A,c]-\mathbb E[\hat\rho])^2]=\sum_x\mathbb E\bigl(\operatorname{tr}(|s\rangle\langle s|\otimes\sigma_{x,Ax+c}\rho)\pi_s(x)-\mathbb E[\operatorname{tr}(|s\rangle\langle s|\otimes\sigma_{x,Ax+c}\rho)\pi_s(x)]\bigr)^2$."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem affine_uncorrelated :
    ∀ {m d : ℕ} (x x' : Bits m), x ≠ x' → ∀ (f g : Bits m → Matrix (Fin d) (Fin d) ℂ), (2 ^ m : ℂ) • ∑ q : SymF2 m × Bits m, f (q.1.1.mulVec x + q.2) * g (q.1.1.mulVec x' + q.2) = (Fintype.card (SymF2 m) : ℂ) • ((∑ u, f u) * (∑ v, g v)) := by sorry

end QuantumOnePCA369.PauliPCA
