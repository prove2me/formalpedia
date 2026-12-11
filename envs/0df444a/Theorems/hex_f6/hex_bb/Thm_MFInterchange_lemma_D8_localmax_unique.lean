-- Prove2me | Theorems.hex_f6.hex_bb.Thm_MFInterchange_lemma_D8_localmax_unique
-- name    : MFInterchange.lemma_D8_localmax_unique
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T04:13:05.670693+00:00
-- url     : https://prove2.me/theorems/f6bbe4c4-35fc-569e-9527-c2b0fddf2976
-- title:
--   Uniqueness of the local maximizer of the interchange free energy off the metastable window
-- statement:
--   Let $d\ge 3$, $\beta>0$ and $F_\beta(x)=\frac\beta2\sum_i x_i^2-\sum_i x_i\log x_i$ on the ordered simplex $\Delta^\downarrow_d$. If $\beta<\beta_{\min}(d)=\inf_{r>1}\beta_d(r)$ with $\beta_d(r)=\frac{r+d-1}{r-1}\log r$, or $\beta>d$, then $F_\beta$ has at most one local maximizer on $\Delta^\downarrow_d$:
--   $$p,q\in\mathrm{LocMax}(F_\beta)\implies p=q.$$
--   Proof idea: by Corollary C.7 every non-uniform local maximizer is $x_r=(r,1,\dots,1)/(r+d-1)$ with $\beta=\beta_d(r)$. Below $\beta_{\min}$ no such $r$ exists. Above $d$ the uniform point is not a local maximizer (first-order perturbation along $(d-1,-1,\dots,-1)$), and two distinct roots $r_1,r_2$ of $\log r=\beta(r-1)/(r+d-1)$ would, via Rolle and Vieta, force $(c_1-1)(c_2-1)=d(d-\beta)<0$ for the critical points $c_i>1$, a contradiction.

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- Uniqueness of the local maximizer in the regime of Lemma D.8: if `d ≥ 3`, `β > 0` and
`β < β_min(d)` or `β > d`, then `F_β` has at most one local maximizer on `Δ↓_d`. -/
theorem lemma_D8_localmax_unique (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 < β)
    (hreg : β < βmin d ∨ (d : ℝ) < β) (p q : Fin d → ℝ)
    (hp : p ∈ localMaxSet d β) (hq : q ∈ localMaxSet d β) : p = q := by sorry

end MFInterchange
