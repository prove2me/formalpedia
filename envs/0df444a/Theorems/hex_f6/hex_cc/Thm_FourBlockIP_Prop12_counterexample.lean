-- Prove2me | Theorems.hex_f6.hex_cc.Thm_FourBlockIP_Prop12_counterexample
-- name    : FourBlockIP.Prop12.counterexample
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:24:34.861882+00:00
-- url     : https://prove2.me/theorems/f6cc4c5b-7279-5de6-9f93-5dbe4d8d2791
-- title:
--   Dilated polyhedra without the IDP and a non-convex value function (KLL, Proposition 12)
-- statement:
--   This is the counterexample construction of Proposition 12 of the source (bullets 2 and 3).
--
--   Let $T\ge 1$ and $k=2T+1$. Let $S\in\{0,1\}^{k\times k}$ be the cyclic shift ($S_{ij}=1$ iff $i\equiv j+1 \pmod k$) and $Q=\sum_{i=0}^{k-1}(-S)^i$. Explicitly, $Q_{ac}=(-1)^{(a-c)\bmod k}$ for $a,c\in\{0,\dots,k-1\}$. Let $A\in\{-1,0,1\}^{(k^2+1)\times 2k}$ be the matrix with $k$ stacked copies of the block row $[\,Q\;\; -I\,]$ followed by the row $[\,\mathbf 1^\top\;\; 0^\top\,]$. Row $r<k^2$ of $A$ is row $r \bmod k$ of $[Q\;-I]$. For $b\in\mathbb Z^{k^2+1}$ put
--
--   $$P_b=\{\,y\in\mathbb R^{2k+(k^2+1)}_{\ge 0} : [A,\,I]\,y=b\,\},$$
--
--   let $b^*=(0,\dots,0,1)$, and define the value function
--
--   $$h(t)=\min\bigl\{\,\|(0,\dots,0,t)-Az\|_1 \;:\; z\in\{0,1\}^{2k}\,\bigr\},\qquad t\in\mathbb Z.$$
--
--   This equals the source's $\min\{\|s\|_1 : Az+s=(0,\dots,0,t),\ z\in\{0,1\}^n,\ s\in\mathbb Z^m\}$. Then for every integer $M$ with $1\le M\le T$:
--
--   1. The dilated polyhedron $M\cdot P_{b^*}$ does not have the integer decomposition property. That is, there are an integer $K'\ge 1$ and an integral point of $K'\cdot(M\cdot P_{b^*})$ that is not a sum of $K'$ integral points of $M\cdot P_{b^*}$.
--   2. With $r^*=T$, the function $h$ violates midpoint convexity at $r^*$ with step $M$:
--
--   $$h(r^*-M)+h(r^*+M)<2\,h(r^*).$$
--
--   The proposition shows that the IDP-after-dilation and the proximity/convexity properties used for 4-block integer programs cannot be strengthened to small dilation factors, even for matrices with entries in $\{-1,0,1\}$ whose polyhedra are $\tfrac12$-integral.
--
--   **Formalization Note** The source's first bullet ($P_b$ is $\tfrac12$-integral for every integral $b$) is not part of this statement; only bullets 2 and 3 are formalized. The IDP is the platform predicate `FourBlockIP.FPT.HasIDP`. The polyhedron is written with variables ordered as $(x,u)\in\mathbb R^{2k}$ followed by the slack $s\in\mathbb R^{k^2+1}$, and $A$, $P$, $b^*$ and $h$ are given inline as `let` bindings.
-- source:
--   KLL 4-Block IP is in FPT, Appendix A, Proposition 12, p. 18-19

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

namespace FourBlockIP.Prop12

open FourBlockIP.FPT

theorem counterexample (T : ℕ) (hT : 1 ≤ T) :
    let K := 2 * T + 1
    let A : Matrix (Fin (K * K + 1)) (Fin (K + K)) ℤ := fun r c =>
      if r.val < K * K then
        (if c.val < K then
          (if c.val ≤ r.val % K then (-1) ^ (r.val % K - c.val)
            else (-1) ^ (r.val % K + K - c.val))
        else if c.val = K + r.val % K then -1 else 0)
      else (if c.val < K then 1 else 0)
    let P : (Fin (K * K + 1) → ℤ) → Set (Fin (K + K + (K * K + 1)) → ℝ) := fun b =>
      {y | (∀ j, 0 ≤ y j) ∧ ∀ r, (∑ c, (A r c : ℝ) * y (Fin.castAdd (K * K + 1) c)) +
        y (Fin.natAdd (K + K) r) = b r}
    let bstar : Fin (K * K + 1) → ℤ := fun r => if r.val = K * K then 1 else 0
    let h : ℤ → ℤ := fun t => Finset.univ.inf' Finset.univ_nonempty
      (fun z : Fin (K + K) → Bool =>
        ∑ r, |(if r.val = K * K then t else 0) - ∑ c, A r c * (if z c then 1 else 0)|)
    (∀ M : ℕ, 1 ≤ M → M ≤ T → ¬ HasIDP ((M : ℝ) • P bstar)) ∧
    (∀ M : ℕ, 1 ≤ M → M ≤ T → h ((T : ℤ) - M) + h ((T : ℤ) + M) < 2 * h T) := by sorry

end FourBlockIP.Prop12
