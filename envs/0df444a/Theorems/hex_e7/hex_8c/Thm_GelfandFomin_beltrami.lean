-- Prove2me | Theorems.hex_e7.hex_8c.Thm_GelfandFomin_beltrami
-- name    : GelfandFomin.beltrami
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:07:13.261589+00:00
-- url     : https://prove2.me/theorems/e78cc4a4-70c1-5b3e-943a-b3e035e84c36
-- title:
--   Beltrami identity: F - y'F_y' = C
-- statement:
--   If $F=F(y,y')$ and $y$ satisfies Euler's equation $\frac{d}{dx}F_{y'}=F_y$ on $[a,b]$, then $F-y'F_{y'}$ is constant on $[a,b]$.
-- source:
--   I. M. Gelfand and S. V. Fomin, Calculus of Variations (Prentice-Hall 1963; Dover 2000), Ch. 1, Sec. 4.2, Case 2, pp. 18-19

import Mathlib

namespace GelfandFomin
open Set
theorem beltrami {F Fy Fp : ℝ → ℝ → ℝ}
    (hF : ∀ u p, HasFDerivAt (fun q : ℝ × ℝ => F q.1 q.2)
      (Fy u p • ContinuousLinearMap.fst ℝ ℝ ℝ + Fp u p • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, p))
    {y y' y'' : ℝ → ℝ} {a b : ℝ}
    (hy : ∀ x ∈ Icc a b, HasDerivAt y (y' x) x) (hy' : ∀ x ∈ Icc a b, HasDerivAt y' (y'' x) x)
    (heul : ∀ x ∈ Icc a b, HasDerivAt (fun t => Fp (y t) (y' t)) (Fy (y x) (y' x)) x) :
    ∀ x ∈ Icc a b, F (y x) (y' x) - y' x * Fp (y x) (y' x) =
      F (y a) (y' a) - y' a * Fp (y a) (y' a) := by sorry
end GelfandFomin
