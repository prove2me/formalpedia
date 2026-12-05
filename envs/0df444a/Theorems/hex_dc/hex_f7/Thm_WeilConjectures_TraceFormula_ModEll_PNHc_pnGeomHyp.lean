-- Prove2me | Theorems.hex_dc.hex_f7.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_pnGeomHyp
-- name    : WeilConjectures.TraceFormula.ModEll.PNHc.pnGeomHyp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:29:18.693692+00:00
-- url     : https://prove2.me/theorems/dcf736f5-7933-53d1-ac1f-6450ff585096
-- title:
--   Geometry of the hyperplane complement in projective space
-- statement:
--   `PNGeomHyp` holds: for every algebraically closed $\Omega$ and $n$ there are a closed immersion $\iota:\mathbb P^n\to\mathbb P^{n+1}$ with affine complement, a closed $\kappa:Z\to\mathbb P^n\times\mathbb P^1$, an isomorphism $e$ between the complements of $\iota$ and $\kappa$, and a scheme $X'$ with locally projective maps $p:X'\to\mathbb P^{n+1}$, $q:X'\to\mathbb P^n\times\mathbb P^1$ and $s$ from the complement of $\iota$, such that both squares formed with the open inclusions are pullbacks.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1d.hex_3c.Def_WeilConjectures_TraceFormula_CorollaryPNHcReduce

open WeilConjectures WeilConjectures.TraceFormula WeilConjectures.TraceFormula.ModEll
open WeilConjectures.TraceFormula.ModEll.PNHc
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.ModEll.PNCd WeilConjectures.TraceFormula.Finiteness
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable (Ω : Type) [Field Ω] (n : ℕ)

theorem WeilConjectures.TraceFormula.ModEll.PNHc.pnGeomHyp : PNGeomHyp := by sorry
