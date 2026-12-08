-- Prove2me | Theorems.hex_e0.hex_dd.Thm_IncompatRoI_eps_faithful
-- name    : IncompatRoI.eps_faithful
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:12.037486+00:00
-- url     : https://prove2.me/theorems/e0dd36f7-e133-5c10-a017-da81d4410d48
-- title:
--   Section 5 — $\epsilon(E,G)=0$ iff $E=G$
-- statement:
--   Let $E^X$ and $G^X$ be POVMs on $A$ with the same outcome set, and $\epsilon(E,G)=\sum_x\|E^x-G^x\|$. Then
--   $$\epsilon(E^X,G^X)=0\iff E^X=G^X.$$
--
--   The error of Theorem 2 is therefore a faithful, state-independent distance between POVMs.
--
--   Differences from the source:
--   - encoding: a quantum system with a finite-dimensional Hilbert space → a finite type `A` (the standard basis of ℂ^A) with `[Nonempty A]`; reason: excludes only the zero space, on which no state exists
-- source:
--   arXiv:2605.11924v3, Section 5, faithfulness of the error ϵ, p. 7

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness

open scoped Matrix ComplexOrder

namespace IncompatRoI

/-- arXiv:2605.11924v3, **Section 5, faithfulness of the error ϵ**, p. 7. For POVMs `E^X, G^X` on
`A`: `ϵ(E, G) = 0` if and only if `E = G`. -/
theorem eps_faithful {A X : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype X]
    (E G : X → Matrix A A ℂ) (hE : IsPOVM E) (hG : IsPOVM G) :
    povmError E G = 0 ↔ E = G := by sorry

end IncompatRoI
