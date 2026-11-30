-- Prove2me | Theorems.hex_fe.hex_2e.Thm_Makespan3_adaptive_eight_job
-- name    : Makespan3.adaptive_eight_job
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-29T15:52:26.193424+00:00
-- url     : https://prove2.me/theorems/fe2ebd56-3e1b-5964-8b07-ed4f0a607d6d
-- title:
--   Adaptive locking: eight-job bound near the static optimum
-- statement:
--   Let $w$ be the real root of $2w^3-w^2+2w-2=0$, $t=1-w$, $Y=w(1+w)$. Let $t\le m\le 201/1000$, suppose fractions of dispatches $i,\dots,i+5$ are $\ge t$ and those of $i,\dots,i+4$ are $\le m$. Put $Z=m(1+w)/(1-m)$, $b=(2w-1)/(2wY-Z)$, $z=Zb$, $c=wb$, $d=w^2b$, $B=1-b$, $C=1-Yb$, $h=(1-z)/2$. After $i$ tiny prefix jobs, release $z$; then $b,c,d$ at $\varepsilon$; then $B,C,h,h$ at $z+\varepsilon$ (scaled so $B$ has size $P$). Offline queues $(z,h,h),(b,B),(c,d,C)$ finish by $1+\varepsilon$; online the last completion is at least $S+yB+C+h$ with $S=tz+b$, $y=\beta_{i+4}(P)$. Hence
--   $$\tfrac32+y+b\bigl(1-y-Y+(t-\tfrac12)Z\bigr)\le\rho.$$

import Definitions.hex_99.hex_97.Def_Makespan3

namespace Makespan3

theorem adaptive_eight_job (w : ℝ) (hw : RootW w) (β : ℕ → ℝ → ℝ)
    (hβ : ∀ k p, 0 < p → 0 ≤ β k p ∧ β k p ≤ 1) (ρ : ℝ) (hS : StrictBound (adaptive β) ρ)
    (m : ℝ) (hm1 : 1 - w ≤ m) (hm2 : m ≤ 201/1000) (i : ℕ)
    (hlo : ∀ j p, i ≤ j → j ≤ i + 5 → 0 < p → 1 - w ≤ β j p)
    (hhi : ∀ j p, i ≤ j → j ≤ i + 4 → 0 < p → β j p ≤ m) (P : ℝ) (hP : 0 < P) :
    3/2 + β (i + 4) P + (2*w - 1) / (2*w*(w*(1+w)) - m*(1+w)/(1-m)) *
      (1 - β (i + 4) P - w*(1+w) + (1/2 - w) * (m*(1+w)/(1-m))) ≤ ρ := by sorry

end Makespan3
