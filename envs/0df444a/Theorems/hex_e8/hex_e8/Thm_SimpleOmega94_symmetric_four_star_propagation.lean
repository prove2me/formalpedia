-- Prove2me | Theorems.hex_e8.hex_e8.Thm_SimpleOmega94_symmetric_four_star_propagation
-- name    : SimpleOmega94.symmetric_four_star_propagation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T16:25:21.362942+00:00
-- url     : https://prove2.me/theorems/e8e8dd9e-4fc0-5da1-895c-059fc66551d7
-- title:
--   Symmetric 4-star propagation: D_4(1,1,1,1) <= 3 implies D_3(1,1,1) = 8/3 and omega >= 9/4 (Theorem 4.5)
-- statement:
--   **Section 4.2 — Theorem 4.5 (Symmetric $4$-Star Propagation):**
--
--   Let $F$ be an infinite field, $X$ a spectral space over $F$ obeying coupled convexity (`hCoupled`), and $\{\mathrm{ray}_i(r) : i \in \mathrm{Fin}\,4,\, r \ge 0\}$ an $S_4$-symmetric homogeneous $4$-star glued at $O \in X$ with $d(\mathrm{ray}_i(a), \mathrm{ray}_j(b)) = a + b$ ($i \neq j$) and $|a - b|$ ($i = j$). If the unit $4$-star hits the tight threshold $D_4(1, 1, 1, 1) \le 3$, then the unit $3$-star hits the sharp value $D_3(1, 1, 1) = \frac{8}{3}$, and consequently the square matrix multiplication exponent over $F$ satisfies
--   \[
--     D_3(1, 1, 1) \;=\; \frac{8}{3}, \qquad \omega_F \;\ge\; \frac{9}{4}.
--   \]

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Definitions.hex_f6.hex_7f.Def_mme_omega
import Mathlib.GroupTheory.Perm.Basic

set_option autoImplicit false

open BigOperators

namespace SimpleOmega94

/-- **Section 4.2 (Symmetric 4-star propagation — Lemma 4.3, Lemma 4.4, Theorem 4.5):**
Over an infinite field `F`, if a `SpectralSpace F` satisfies coupled convexity and contains an
`S_4`-symmetric homogeneous `4`-star glued at `O` whose unit `4`-star has scale `D_4(1, 1, 1, 1) ≤ 3`,
then its unit `3`-star hits `D_3(1, 1, 1) = 8 / 3`, and consequently `9 / 4 ≤ MME.matMulExp F`. -/
theorem symmetric_four_star_propagation
    (F : Type) [Field F] [Infinite F]
    (X : SpectralSpace F)
    (hCoupled : ∀ {d m : ℕ} (hd : 1 < d) (hm : 1 < m) (x : Fin d → X.carrier)
        (a b z : Fin m → Fin d) (t : Fin m → ℝ),
      (∀ r, 0 ≤ t r ∧ t r ≤ 1) →
      (∀ r, dist (x (a r)) (x (z r)) = t r * dist (x (a r)) (x (b r)) ∧
            dist (x (z r)) (x (b r)) = (1 - t r) * dist (x (a r)) (x (b r))) →
      ∀ (μ : (Fin m → Bool) → ℝ),
        (∀ v, 0 ≤ μ v) → (∑ v, μ v = 1) →
        (∀ r, (∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => v r = true), μ v) = t r) →
        ∀ (T : MME.TensorObj F m), T.t ≠ 0 →
          (X.price hd x).eval (relabelObj F z T) ≤
            ∑ v : Fin m → Bool, μ v *
              (X.price hd x).eval (relabelObj F (fun r => if v r then b r else a r) T))
    (O : X.carrier) (ray : Fin 4 → ℝ → X.carrier)
    (hray0 : ∀ i : Fin 4, ray i 0 = O)
    (hdistO : ∀ (i : Fin 4) (r : ℝ), 0 ≤ r → dist O (ray i r) = r)
    (hdist_ne : ∀ (i j : Fin 4) (a b : ℝ), i ≠ j → 0 ≤ a → 0 ≤ b →
      dist (ray i a) (ray j b) = a + b)
    (hdist_eq : ∀ (i : Fin 4) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      dist (ray i a) (ray i b) = |a - b|)
    (hHomog : ∀ {d : ℕ} (hd : 1 < d) (idx : Fin d → Fin 4) (r : Fin d → ℝ),
      (∀ s, 0 ≤ r s) → ∀ lam : ℝ, 0 < lam → ∀ T : MME.TensorObj F d, T.t ≠ 0 →
        (X.price hd (fun s => ray (idx s) (lam * r s))).eval T =
          lam * (X.price hd (fun s => ray (idx s) (r s))).eval T)
    (hSymm : ∀ {d : ℕ} (hd : 1 < d) (σ : Equiv.Perm (Fin 4))
      (idx : Fin d → Fin 4) (r : Fin d → ℝ),
      (∀ s, 0 ≤ r s) → ∀ T : MME.TensorObj F d, T.t ≠ 0 →
        (X.price hd (fun s => ray (σ (idx s)) (r s))).eval T =
          (X.price hd (fun s => ray (idx s) (r s))).eval T)
    (hTight : (X.price (by omega : 1 < 4) (fun i : Fin 4 => ray i 1)).scale ≤ 3) :
    (X.price (by omega : 1 < 3) (fun i : Fin 3 => ray i.castSucc 1)).scale = (8 : ℝ) / 3 ∧
      (9 : ℝ) / 4 ≤ MME.matMulExp F := by
  sorry

end SimpleOmega94
