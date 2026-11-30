-- Prove2me | Theorems.hex_fb.hex_62.Thm_UnaryParityLifting_Exact_Aux_average_eq_sampled
-- name    : UnaryParityLifting.Exact.Aux.average_eq_sampled
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:12:07.981158+00:00
-- url     : https://prove2.me/theorems/fb626a4a-c6df-4df5-8eb6-530a2d8f9048
-- title:
--   Two-stage sampling formula for the averaging operator
-- statement:
--   Let $g:\{0,1\}^m\to\{0,1\}$ be surjective and let $\mu$ be a law on pairs $\sigma=(\sigma_0,\sigma_1)$ of partial assignments such that, for each $b$, filling the stars of $\sigma_b$ with independent uniform bits gives the uniform distribution on $g^{-1}(b)$ (as in Lemma 3.6). Sample $\sigma_1,\dots,\sigma_N$ independently from $\mu$; given $z\in\{0,1\}^N$, use $\sigma_{i,z_i}$ in block $i$ and fill all stars with independent uniform bits. Then for every $f:\{0,1\}^{mN}\to\mathbb R$,
--   $$(A_gf)(z)=\mathbb E_{\sigma}\,\mathbb E_q\big[f(X(\sigma,z,q))\big],$$
--   i.e. the resulting assignment is distributed as $U_{g,z}$.
--
--   This is the last paragraph of Section 3.1 (p.10): "For $N$ blocks, we first sample pairs $\sigma_i$ independently. Given $z$, we use $\sigma_{i,z_i}$ in block $i$ and fill all stars independently with uniform bits. This gives the uniform distribution $U_{g,z}$." It is the starting point of the proof of Lemma 3.8.
-- source:
--   Alekseev, Lifting to Unary Sherali–Adams over Parities, STOC 2027 submission #567 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/567.pdf, p.10, end of Section 3.1; p.11, proof of Lemma 3.8

import Mathlib
import Definitions.hex_d0.hex_d2.Def_UnaryParityLifting_Exact_partialAssignments

namespace UnaryParityLifting.Exact.Aux

theorem average_eq_sampled {m N : ℕ} (g : (Fin m → Bool) → Bool) (hg : Function.Surjective g)
    (μ : PairLaw m) (hμ : ∀ b x, completionLaw μ b x = fiberProbability g b x)
    (f : (Fin N × Fin m → Bool) → ℝ) (z : Fin N → Bool) :
    average g f z = ∑ σ : Fin N → SamplerPair m, (∏ i, (μ.probability (σ i) : ℝ)) *
      ∑ X : Fin N × Fin m → Bool,
        (∏ i, completionProbability (selectPartial (σ i) (z i)) (fun j => X (i, j))) * f X := by sorry

end UnaryParityLifting.Exact.Aux
