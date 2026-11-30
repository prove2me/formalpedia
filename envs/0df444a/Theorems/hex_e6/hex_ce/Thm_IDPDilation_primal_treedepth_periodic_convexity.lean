-- Prove2me | Theorems.hex_e6.hex_ce.Thm_IDPDilation_primal_treedepth_periodic_convexity
-- name    : IDPDilation.primal_treedepth_periodic_convexity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:51:24.103939+00:00
-- url     : https://prove2.me/theorems/e6cec976-4dc7-5ca9-b659-263ac5d282ba
-- title:
--   Periodic convexity on $\mathbb Z^d\times\{0\}$ for bounded primal treedepth (Corollary 15 + Lemma 17, as in the proof of Theorem 21)
-- statement:
--   Let $d,e,\Delta\in\mathbb Z_{\ge0}$. There is a positive integer $M=M(d,e,\Delta)$ with the following property. Let $A\in\{-\Delta,\dots,\Delta\}^{(d+m')\times n}$ be an integer matrix of primal treedepth at most $e$, for any $m'$ and $n$, let $r\in\mathbb Z^{d+m'}$, and let $f:\mathbb R^n\to\mathbb R\cup\{+\infty\}$ be separable convex. Then the value function
--
--   $$z\ \mapsto\ h(z)=\min\Big\{f(x)\ :\ Ax=r+M\begin{bmatrix}z\\0\end{bmatrix},\ x\in\mathbb Z^n\Big\},\qquad z\in\mathbb Z^d,$$
--
--   with values in $\mathbb R\cup\{\pm\infty\}$, is convex extensible on $\mathbb Z^d$.
--
--   This is the primal-treedepth half of the periodic convexity statement used in the proof of Theorem 21 (mixed integer programs whose integer part has bounded treedepth), with the Klein–Reuter $\ell_\infty$-Graver bound in place of the dual-treedepth Graver bound. The dual-treedepth half is `IDPDilation.dual_treedepth_periodic_convexity`.
--
--   **Formalization Note** Only the existence of $M$ is stated. Primal treedepth is `IDPDilation.DualTDLe A.transpose e Finset.univ`, the value function is the platform's `valueFn`, and convex extensibility is `ConvexExtensibleOnExt`. The first $d$ rows are those that vary, matching Lemma 17.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix C, pp. 38–39, proof of Theorem 21: 'The constraint matrix [A, I] has primal or dual treedepth at most d + 1. Therefore, we have that [A, I] has the IDP after an N-dilation for N being the product of the multipliers from Corollaries 13 and 15 … adding another (submatrix of an) identity matrix increases the treedepth by at most 1, which allows us to apply Lemma 17 for d′ = k and U being the maximum of the Graver complexity bounds … [30] for matrices with bounded … primal treedepth. This yields an M, depending only on Δ, d and k, which guarantees the convex extensibility of (12).' Cited as [Lig26] in the mission source.

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth

namespace IDPDilation

open FourBlockIP.FPT

theorem primal_treedepth_periodic_convexity (d e Δ : ℕ) : ∃ M : ℕ, 0 < M ∧
    ∀ {m' n : ℕ} (A : Matrix (Fin (d + m')) (Fin n) ℤ), (∀ i j, |A i j| ≤ (Δ : ℤ)) →
      DualTDLe A.transpose e Finset.univ → ∀ (r : Fin (d + m') → ℤ) (f : SepConvexExt n),
        ConvexExtensibleOnExt (fun z : Fin d → ℤ => valueFn A f r M
          (fun a => Sum.elim z (0 : Fin m' → ℤ) (finSumFinEquiv.symm a))) Set.univ := by sorry

end IDPDilation
