-- Prove2me | Theorems.hex_ee.hex_af.Thm_IDPDilation_uniform_jensen_bounded
-- name    : IDPDilation.uniform_jensen_bounded
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:33:28.5427+00:00
-- url     : https://prove2.me/theorems/eeafbe49-a6dd-5180-be3d-539577a0c4d8
-- title:
--   Discrete Jensen inequality for periodic value functions, bounded offsets (Ligthart, proof of Lemma 17)
-- statement:
--   Let $\mathcal A$ be a class of integer matrices that is closed under inverting columns and has the IDP after an $N$-dilation, $N\ge1$. Let $A\in\mathcal A$ be $m\times n$, $r\in\mathbb Z^m$, $E\in\mathbb Z^{m\times d}$, and let $B,\ell\ge0$ satisfy $(2dB+1)^d\le2^\ell$; put $M=2^\ell N$. Let $f(x)=\sum_{j=1}^n g_j(x_j)$ be separable convex with convex $g_j:\mathbb R\to\mathbb R$.
--
--   Suppose $k\ge1$, and that $x_1,\dots,x_k\in\mathbb Z^n$ and $z_1,\dots,z_k\in\mathbb Z^d$ satisfy
--
--   $$Ax_i=r+M\,Ez_i,\qquad\|z_i\|_\infty\le B,\qquad z_1+\dots+z_k=0 .$$
--
--   Then for every $\varepsilon>0$ there is an integral solution $\hat x\in\mathbb Z^n$ of $A\hat x=r$ with
--
--   $$k\,f(\hat x)\le\sum_{i=1}^kf(x_i)+\varepsilon .$$
--
--   Equivalently, the value function $h(w)=\inf\{f(x):Ax=r+M\,Ew,\ x\in\mathbb Z^n\}$ satisfies
--
--   $$h(0)\le\frac1k\sum_{i=1}^kh(z_i)$$
--
--   whenever the $z_i$ are bounded by $B$ and sum to zero. Up to the rational-LP reduction of arbitrary convex weights to uniform ones, this is the discrete Jensen inequality behind Ligthart's periodic convexity theorem (Lemma 17, inequality (10)). In the source $E=[I;O]$, and Lemma 16 provides the bound $B$.
--
--   **Formalization Note** The objective is real-valued, i.e. the finite-everywhere function $\tilde f$ of the source. The value-function form is expressed through the $\varepsilon$-statement, so no minimizer needs to exist.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, pp. 18-19, proof of Lemma 17, finite case: 'it suffices to show that h(0) ≤ (1/k) Σ_i h(z̃_i)', obtained by applying Claim 17.1 to x_1,...,x_k and a (near-)minimizer x* of the finite objective f̃ over Ax = r. Here for offsets with ||z_i||_inf <= B (the situation after Lemma 16) and real-valued separable convex f.

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

namespace IDPDilation

open FourBlockIP.FPT

theorem uniform_jensen_bounded (cls : MatrixClass) (N : ℕ) (hN : 0 < N) (hIDP : IDPAfterDilation cls N)
    (hcls : ClosedUnderInvertingColumns cls) {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (E : Matrix (Fin m) (Fin d) ℤ) (r : Fin m → ℤ)
    (B ℓ : ℕ) (hℓ : (2 * d * B + 1) ^ d ≤ 2 ^ ℓ) (k : ℕ) (hk : 0 < k) (x : Fin k → Fin n → ℤ)
    (z : Fin k → Fin d → ℤ) (hzB : ∀ i j, |z i j| ≤ (B : ℤ)) (hz : ∑ i, z i = 0)
    (hx : ∀ i, (fun a => ∑ j, A a j * x i j) = r + ((2 ^ ℓ * N : ℕ) : ℤ) • (E.mulVec (z i)))
    (g : Fin n → ℝ → ℝ) (hg : ∀ j, ConvexOn ℝ Set.univ (g j)) (ε : ℝ) (hε : 0 < ε) :
    ∃ xh : Fin n → ℤ, (fun a => ∑ j, A a j * xh j) = r ∧
      (k : ℝ) * ∑ j, g j (xh j) ≤ ∑ i, ∑ j, g j (x i j) + ε := by sorry

end IDPDilation
