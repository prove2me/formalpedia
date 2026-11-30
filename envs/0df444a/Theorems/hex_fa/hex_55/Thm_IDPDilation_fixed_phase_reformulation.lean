-- Prove2me | Theorems.hex_fa.hex_55.Thm_IDPDilation_fixed_phase_reformulation
-- name    : IDPDilation.fixed_phase_reformulation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:53:14.435292+00:00
-- url     : https://prove2.me/theorems/fa559029-5139-48c3-9acd-a6f1c69de38f
-- title:
--   Fixed-phase value-function reformulation of a two-stage integer program (Ligthart, proof of Lemma 18)
-- statement:
--   Consider a two-stage integer program with first-stage variables $y\in\mathbb Z^p$ and second-stage variables $x\in\mathbb Z^n$, coupled through $Cy+Ax=b$, where $C\in\mathbb Z^{m\times p}$, $A\in\mathbb Z^{m\times n}$, $b\in\mathbb Z^m$. Let $g:\mathbb Z^p\to\mathbb R$ be a first-stage objective, $F:\mathbb Z^n\to\mathbb R\cup\{\pm\infty\}$ a second-stage objective, and $Y\subseteq\mathbb Z^p$ a set of admissible first-stage points. Fix a modulus $M\in\mathbb Z_{\ge0}$ and a phase $\hat r\in\mathbb Z^p$, and consider the second-stage value function
--
--   $$h(z)=\inf\{F(x): Ax=(b-C\hat r)+Mz,\ x\in\mathbb Z^n\},\qquad z\in\mathbb Z^m .$$
--
--   Then the fixed-phase problem, in which $y$ ranges over the residue class $\hat r+M\mathbb Z^p$, can be rewritten as a problem in the first-stage variables only:
--
--   $$\inf\{g(y)+F(x): y=\hat r+Mv\in Y,\ Cy+Ax=b,\ v\in\mathbb Z^p,\ x\in\mathbb Z^n\}=\inf\{g(\hat r+Mv)+h(-Cv): \hat r+Mv\in Y,\ v\in\mathbb Z^p\}.$$
--
--   All infima are taken in the extended reals $\overline{\mathbb R}$; an empty set has infimum $+\infty$.
--
--   This is the reformulation (15) $\to$ (16) in Ligthart's algorithmic framework (Lemma 18). After guessing the residue $\hat r$ of the first-stage variables modulo the period $M$, the second stage enters only through its value function at $-Cv$. By periodic convexity (Lemma 17), $h$ is convex extensible, so the reformulated problem is a low-dimensional convex integer program.
--
--   **Formalization Note** In the source the second-stage system is $[A,I][x;s]=(b+[-C\hat r;0])+M[z;0]$ with objective $f(x)+\delta(s)$ and first-stage constraints $V(\hat r+Mv)\le w$. Here these are abstracted: the slack and penalty are absorbed into $A$ and $F$, the offset $[\cdot;0]$ into $C$, and the polyhedral constraint into the set $Y$.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, p. 21, proof of Lemma 18: substituting y = r̂ + Mv in (15) gives the fixed-phase problem, which is reformulated as (16) min{ g(r̂ + Mv) + h(−Cv) | MVv ≤ w − Vr̂, v ∈ Z^p } with the value function h(z) = min{ f(x) + δ(s) | [A, I][x; s] = (b + [−Cr̂; 0]) + M[z; 0] }. Here the second-stage objective is an arbitrary F (covering f + δ), the first-stage constraint set is an arbitrary Y, and minima are infima in the extended reals.

import Mathlib

namespace IDPDilation

theorem fixed_phase_reformulation {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (C : Matrix (Fin m) (Fin p) ℤ) (b : Fin m → ℤ) (M : ℕ) (rhat : Fin p → ℤ)
    (Y : Set (Fin p → ℤ)) (g : (Fin p → ℤ) → ℝ) (F : (Fin n → ℤ) → EReal) :
    sInf {t | ∃ (v : Fin p → ℤ) (x : Fin n → ℤ), rhat + (M : ℤ) • v ∈ Y ∧
        (fun i => ∑ j, C i j * (rhat + (M : ℤ) • v) j) + (fun i => ∑ j, A i j * x j) = b ∧
        t = (g (rhat + (M : ℤ) • v) : EReal) + F x} =
      sInf {t | ∃ v : Fin p → ℤ, rhat + (M : ℤ) • v ∈ Y ∧
        t = (g (rhat + (M : ℤ) • v) : EReal) +
          sInf {s | ∃ x : Fin n → ℤ,
            (fun i => ∑ j, A i j * x j) =
              (b - fun i => ∑ j, C i j * rhat j) + (M : ℤ) • (fun i => -∑ j, C i j * v j) ∧
            s = F x}} := by sorry

end IDPDilation
