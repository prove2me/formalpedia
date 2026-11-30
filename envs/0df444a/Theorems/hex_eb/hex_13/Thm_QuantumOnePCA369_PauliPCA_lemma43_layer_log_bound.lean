-- Prove2me | Theorems.hex_eb.hex_13.Thm_QuantumOnePCA369_PauliPCA_lemma43_layer_log_bound
-- name    : QuantumOnePCA369.PauliPCA.lemma43_layer_log_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:12:14.76703+00:00
-- url     : https://prove2.me/theorems/eb138ae0-5b3a-5566-a488-e6fa7d56bf32
-- title:
--   $(\ell+1)\log(kn/(p_\ell\delta))\le n^2\log(n^2k/(\Delta\varepsilon\delta))$
-- statement:
--   Let $n\ge1$, $0\le\ell<n$, $k\ge1$ and $\Delta,\varepsilon,\delta\in(0,1]$. Put $p=\varepsilon\Delta/n$ and $p_\ell=p/2^\ell$. Then
--
--   $$(\ell+1)\log\frac{k\,n}{p_\ell\,\delta}\le n^2\log\frac{n^2k}{\Delta\varepsilon\delta}.$$
--
--   In the proof of Lemma 4.3, Lemma 3.7 is applied at every layer $\ell\in\{0,\dots,n-1\}$ with mass threshold $p_\ell=p/2^\ell$ and confidence $\delta/n$, so that a union bound over the $n$ layers costs total failure probability $\delta$. Lemma 3.7 then bounds the layer-$\ell$ error sum by a constant times $k(\ell+1)\log\big(k/(p_\ell\cdot\delta/n)\big)/M$. This lemma converts that layer-dependent factor into the uniform factor $kn^2\log(n^2k/(\Delta\varepsilon\delta))/M$ that appears in the paper, with constant $1$.
--
--   **Formalization Note** $\log$ is the natural logarithm, and $p_\ell\cdot\delta/n$ is written as $\big((\varepsilon\Delta/n)/2^\ell\cdot\delta\big)/n$, i.e. the argument is $kn/((\varepsilon\Delta/n)/2^\ell\cdot\delta)$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 17): "By Lemma 3.7 and conditioning, it holds with probability at least $1-\delta$ that for all $\ell\in\{0,\dots,n-1\}$, $\sum_{s:\,\mathrm{tr}(|s\rangle\langle s|\otimes I\rho)\ge p/2^\ell}\frac{\|\xi_s\|_\infty^2}{\mathrm{tr}(|s\rangle\langle s|\otimes I\rho)}\lesssim\frac{kn^2\log(n^2k/(\Delta\varepsilon\delta))}{M}$", where Lemma 3.7 (p. 11) gives $\lesssim k(\ell+1)\log(k/p_\ell\delta)/M$ at layer $\ell$ with $p_\ell=p/2^\ell$, and Algorithm 4 sets $p=\varepsilon\Delta/n$.

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem lemma43_layer_log_bound :
    ∀ (n ℓ : ℕ) (k Δ ε δ : ℝ), 1 ≤ k → 0 < Δ → Δ ≤ 1 → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 → ℓ < n → ((ℓ : ℝ) + 1) * Real.log (k * n / ((ε * Δ / n) / 2 ^ ℓ * δ)) ≤ (n : ℝ) ^ 2 * Real.log ((n : ℝ) ^ 2 * k / (Δ * ε * δ)) := by sorry

end QuantumOnePCA369.PauliPCA
