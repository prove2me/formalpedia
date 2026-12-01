-- Prove2me | Theorems.hex_e3.hex_2c.Thm_BvH16_lemma_2_2
-- name    : BvH16.lemma_2_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:58:58.893924+00:00
-- url     : https://prove2.me/theorems/e32c511b-fcf8-50aa-8ba4-4fc1b917a99e
-- title:
--   Bandeira–van Handel Lemma 2.2: $\mathbb E[\|Y_r\|^{2p}]^{1/2p}\le2\sqrt r+2\sqrt{2p}$ for the GOE-type matrix $Y_r$
-- statement:
--   Let $Y_r$ be the $r\times r$ symmetric random matrix whose entries $\{(Y_r)_{ij}: i\le j\}$ (diagonal included) are independent standard Gaussian $N(0,1)$ random variables. Then for every integer $p\ge2$
--
--   $$
--   \mathbb E\big[\|Y_r\|^{2p}\big]^{1/2p}\;\le\;2\sqrt r+2\sqrt{2p},
--   $$
--
--   where $\|\cdot\|$ denotes the spectral norm. Equivalently, $\|Y_r\|^{2p}$ is integrable and $\mathbb E\|Y_r\|^{2p}\le(2\sqrt r+2\sqrt{2p})^{2p}$.
--
--   This is Lemma 2.2 of Bandeira and van Handel. It is the only place in their proof of the sharp bound $\mathbb E\|X\|\lesssim 2\sigma+\sigma_*\sqrt{\log n}$ where Gaussian process theory enters: the expectation of the largest eigenvalue is bounded by $2\sqrt r$ through Slepian/Sudakov–Fernique comparison with $2\langle v,g\rangle$, and the fluctuations are controlled by Gaussian concentration.
--
--   **Formalization Note** The matrix is parametrised by a vector $g$ indexed by pairs $(i,j)$ with $i\le j$, distributed as the product of standard Gaussian laws, and $(Y_r)_{ij}=g_{\min(i,j),\max(i,j)}$. The norm is `matrixOpNorm`. Integrability of $\|Y_r\|^{2p}$ is part of the conclusion.
-- source:
--   A. S. Bandeira and R. van Handel, Sharp nonasymptotic bounds on the norm of random matrices with independent entries, Ann. Probab. 44(4) (2016) 2479-2506, https://arxiv.org/abs/1408.6185, Lemma 2.2, p. 6

import Mathlib
import Definitions.hex_c9.hex_7b.Def_HighDimProb_RandomMatrices_matrixOpNorm

open scoped Matrix
open HighDimProb.RandomMatrices
open MeasureTheory ProbabilityTheory

namespace BvH16

theorem lemma_2_2 (r p : ℕ) (hp : 2 ≤ p) :
    Integrable (fun g : {q : Fin r × Fin r // q.1 ≤ q.2} → ℝ =>
        matrixOpNorm (Matrix.of fun i j => g ⟨(min i j, max i j), min_le_max⟩) ^ (2 * p))
      (Measure.pi fun _ => gaussianReal 0 1) ∧
    ∫ g, matrixOpNorm (Matrix.of fun i j => g ⟨(min i j, max i j), min_le_max⟩) ^ (2 * p)
        ∂(Measure.pi fun _ : {q : Fin r × Fin r // q.1 ≤ q.2} => gaussianReal 0 1) ≤
      (2 * Real.sqrt r + 2 * Real.sqrt (2 * p)) ^ (2 * p) := by sorry

end BvH16
