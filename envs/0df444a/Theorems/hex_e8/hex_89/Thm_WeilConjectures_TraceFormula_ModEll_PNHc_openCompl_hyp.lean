-- Prove2me | Theorems.hex_e8.hex_89.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_openCompl_hyp
-- name    : WeilConjectures.TraceFormula.ModEll.PNHc.openCompl_hyp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T23:13:52.233009+00:00
-- url     : https://prove2.me/theorems/e88998cd-4f23-561d-b7f3-7d57b99206c5
-- title:
--   The complement of the hyperplane is the standard affine chart
-- statement:
--   For a commutative ring $R$ and $n\in\mathbb N$, the open complement of the hyperplane $\{x_{n+1}=0\}$ (`hyp R n`) in $\mathbb P^{n+1}_R$ equals the standard open $D_+(x_{n+1})$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_51.Def_WeilConjectures_TraceFormula_CorollaryPNHcHyper

open WeilConjectures WeilConjectures.TraceFormula WeilConjectures.TraceFormula.ModEll
open WeilConjectures.TraceFormula.ModEll.PNHc
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization
open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R : Type) [CommRing R] (n : ℕ)

theorem WeilConjectures.TraceFormula.ModEll.PNHc.openCompl_hyp : openCompl (hyp R n) = DX R (n + 1) (Fin.last (n + 1)) := by sorry
