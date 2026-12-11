-- Prove2me | Theorems.hex_f5.hex_4a.Thm_MFInterchange_corollary_C_7
-- name    : MFInterchange.corollary_C_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:59.681502+00:00
-- url     : https://prove2.me/theorems/f54a8a1f-a4c8-586b-8368-fdaee4dea9ff
-- title:
--   Corollary C.7 — every non-uniform local maximum of $F_\beta$ is $x_r=(r,1,\dots,1)/(r+d-1)$ with $r>1$, $\beta=\beta_d(r)$
-- statement:
--   For $d\ge2$ and $\beta>0$: if $x\in\Delta^\downarrow_d$ is a local maximizer of $F_\beta$ on $\Delta^\downarrow_d$ and $x\ne u=(1/d,\dots,1/d)$, then there is $r>1$ with $\beta=\beta_d(r)=\frac{r+d-1}{r-1}\log r$ and $x=x_r=\big(\frac r{r+d-1},\frac1{r+d-1},\dots,\frac1{r+d-1}\big)$.
--
--   Differences from the source:
--   - generalization: Section C.2 applies the corollary with d ≥ 3 (Theorem 3.7) → every d ≥ 2 (the paper's standing range, p. 8); reason: for d = 2 every non-uniform interior critical point has k = 1 in (C.43), so (C.44)–(C.45) give the same conclusion; the statement specializes to d ≥ 3
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Corollary C.7, p. 29

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Corollary C.7** (arXiv:2610.01987v2, p. 29). Every non-uniform local maximum of `F_β` on
`Δ↓_d` is `x_r = (r, 1, …, 1)/(r + d − 1)` with `r > 1` and `β = β_d(r)` (for every `d ≥ 2`, the
standing range of p. 8; Section C.2 applies it with `d ≥ 3`). -/
theorem corollary_C_7 (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β) (x : Fin d → ℝ)
    (hx : x ∈ localMaxSet d β) (hu : x ≠ unif d) :
    ∃ r : ℝ, 1 < r ∧ β = βd d r ∧ x = xr d r := by sorry

end MFInterchange
