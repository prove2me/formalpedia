-- Prove2me | Theorems.hex_e8.hex_ad.Thm_LeCun1988_lagrangian_deriv_B
-- name    : LeCun1988.lagrangian_deriv_B
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:00:08.780057+00:00
-- url     : https://prove2.me/theorems/e8ad5e2c-7d91-55df-8ded-f8bca8a715d5
-- title:
--   First condition: derivative in B(k+1)
-- statement:
--   For $k<N$, the derivative of the Lagrange function $L=C(X(N))+\sum_{k<N}B(k+1)(X(k+1)-F_k(X(k),W(k)))$ in the multiplier $B(k+1)$ is $\psi\mapsto\psi(X(k+1)-F_k(X(k),W(k)))$.
-- source:
--   Y. LeCun, A Theoretical Framework for Back-Propagation, Proc. 1988 Connectionist Models Summer School (Morgan Kaufmann), pp. 21-28, http://yann.lecun.com/exdb/publis/pdf/lecun-88.pdf eq. (1) and Section 2.2.1

import Definitions.hex_56.hex_82.Def_LeCun1988_Defs
import Mathlib

namespace LeCun1988
theorem lagrangian_deriv_B {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {C : E → ℝ} {F : ℕ → E → Θ → E} {N : ℕ} {X : ℕ → E}
    {W : ℕ → Θ} {B : ℕ → E →L[ℝ] ℝ} {k : ℕ} (hk : k < N) :
    HasFDerivAt (fun b => lagrangian C F N X W (Function.update B (k + 1) b))
      (ContinuousLinearMap.apply ℝ ℝ (X (k + 1) - F k (X k) (W k))) (B (k + 1)) := by sorry
end LeCun1988
