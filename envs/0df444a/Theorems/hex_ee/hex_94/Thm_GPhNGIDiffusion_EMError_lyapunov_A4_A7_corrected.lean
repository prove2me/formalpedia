-- Prove2me | Theorems.hex_ee.hex_94.Thm_GPhNGIDiffusion_EMError_lyapunov_A4_A7_corrected
-- name    : GPhNGIDiffusion.EMError.lyapunov_A4_A7_corrected
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:23:04.993163+00:00
-- url     : https://prove2.me/theorems/ee9472be-cce5-5825-91d0-ef33912794b8
-- title:
--   (A.4)–(A.7): the Lyapunov function $V$ and $\mathcal AV\le -c_1V+\breve c_1$ (sign-corrected)
-- statement:
--   Consider the limiting diffusion with drift $g$ and generator $\mathcal A$ of a model, and let $R=(I-P')\mathrm{diag}(v)$, $e=(1,\dots,1)'$. There exist a positive definite matrix $\tilde Q$ with $\sum_{i,j}|\tilde Q_{ij}|=1$ such that
--   $$
--   \tilde Q(-R)+(-R)'\tilde Q<0,\qquad \tilde Q(-(I-pe')R)+(-R'(I-ep'))\tilde Q\le 0,
--   $$
--   and constants $\kappa>0$, $\hat c_2>0$, $c_1>0$, $\breve c_1>0$ such that the function
--   $$
--   V(y)=(e'y)^2+\kappa\,[y-p\phi(e'y)]'\tilde Q\,[y-p\phi(e'y)]+\hat c_2
--   $$
--   is a Lyapunov function of the model with constants $c_1,\breve c_1$:
--
--   1. $V\in C^2(\mathbb R^d,\mathbb R_+)$;
--   2. $\hat c_1|y|^2\le V(y)\le \hat C|y|^2+\hat C'$ for all $y$ (A.5);
--   3. $|\nabla V(y)|\le C(1+|y|)$ for all $y$ (A.6);
--   4. $\mathcal AV(y)\le -c_1V(y)+\breve c_1$ for all $y\in\mathbb R^d$ (A.7).
--
--   Here $\phi$ is the $C^2$ cutoff $\phi(z)=z$ for $z\ge0$, $\phi(z)=-\tfrac12$ for $z\le-1$, $\phi(z)=-\tfrac12z^4-z^3+z$ for $-1<z<0$.
--
--   This Lyapunov function drives every ergodicity and moment estimate of the paper, for the diffusion (Lemma A.1) and for the Euler–Maruyama chain (Lemma A.4, Proposition 2.1).
--
--   **Formalization Note** The inequality $A<0$ is negative definiteness and $A\le 0$ negative semidefiniteness; so the first condition is stated as positive definiteness of $\tilde QR+R'\tilde Q$, and the second as positive semidefiniteness of $\tilde Q(I-pe')R+R'(I-ep')\tilde Q$. This corrects the milestone statement `GPhNGIDiffusion.EMError.lyapunov_A4_A7`, whose first condition asserted positive definiteness of $-(\tilde QR+R'\tilde Q)$ (the opposite sign) and was disproved. The paper takes $\tilde Q$ from Dieker and Gao [19, Theorem 1] and the constants from their proof of Theorem 3; the statement asserts their existence.
-- source:
--   Jin, Pang, Xu & Xu, arXiv:2209.07361v1, Appendix A, pp. 23-24, (A.4)-(A.7); Dieker & Gao, Ann. Appl. Probab. 23(4) 2013, Theorem 1 and Eqs. (5.22)-(5.24) (arXiv:1107.2873v3, pp. 10, 16)

import Mathlib
import Definitions.hex_94.hex_f8.Def_EthierKurtz_SDEState
import Definitions.hex_0a.hex_d4.Def_GPhNGIDiffusion_EMError_Model
import Definitions.hex_9c.hex_cb.Def_GPhNGIDiffusion_EMError_Diffusion
import Definitions.hex_08.hex_b5.Def_GPhNGIDiffusion_EMError_Lyapunov

open Matrix

namespace GPhNGIDiffusion.EMError

/-- (A.4)–(A.7), pp. 23–24, with the sign of the first matrix inequality as in the source:
for every model there are a positive definite matrix `Q̃` with `∑ |Q̃_ij| = 1`,
`Q̃(−R) + (−R)′Q̃ < 0` (i.e. `Q̃R + R′Q̃` positive definite) and
`Q̃(−(I − pe′)R) + (−R′(I − ep′))Q̃ ≤ 0`, and constants `κ, ĉ₂ > 0`, such that
`V(y) = (e′y)² + κ[y − pφ(e′y)]′Q̃[y − pφ(e′y)] + ĉ₂` is a `C²` Lyapunov function satisfying
(A.5), (A.6) and (A.7) with some constants `c₁, c̆₁ > 0`. -/
theorem lyapunov_A4_A7_corrected {d : ℕ} (M : Model d) :
    ∃ (Q : Matrix (Fin d) (Fin d) ℝ) (κ c2 c₁ c₁' : ℝ),
      Q.PosDef ∧ (∑ i, ∑ j, |Q i j|) = 1 ∧
      (Q * M.R + M.Rᵀ * Q).PosDef ∧
      (Q * ((1 - Matrix.of (fun i (_ : Fin d) => M.p i)) * M.R)
        + (M.Rᵀ * (1 - Matrix.of (fun (_ : Fin d) j => M.p j))) * Q).PosSemidef ∧
      0 < κ ∧ 0 < c2 ∧
      IsLyapunovFn M (lyapunovA4 M Q κ c2) c₁ c₁' := by sorry

end GPhNGIDiffusion.EMError
