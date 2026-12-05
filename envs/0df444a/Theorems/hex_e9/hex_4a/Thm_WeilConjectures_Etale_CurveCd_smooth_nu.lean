-- Prove2me | Theorems.hex_e9.hex_4a.Thm_WeilConjectures_Etale_CurveCd_smooth_nu
-- name    : WeilConjectures.Etale.CurveCd.smooth_nu
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:16:51.800601+00:00
-- url     : https://prove2.me/theorems/e94abfc7-415c-5902-b090-322a1c0870a2
-- title:
--   The normalization of a reduced proper curve in its smooth locus is smooth
-- statement:
--   Let $K$ be algebraically closed and $c:Z\to\operatorname{Spec}K$ proper with $Z$ reduced and $\dim Z\le 1$. Then $c\circ\nu$ is smooth, where $\nu$ is the normalization of $Z$ in its smooth locus.
-- source:
--   Standard fact (a normal curve over an algebraically closed field is smooth); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ca.hex_8f.Def_WeilConjectures_Etale_CurveCdReduced

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.CurveCd
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K]
variable {Z : Scheme.{0}} (c : Z ⟶ Spec (.of K)) [IsProper c]

theorem WeilConjectures.Etale.CurveCd.smooth_nu [IsReduced Z] (hdim : topologicalKrullDim Z ≤ 1) : Smooth (nu c ≫ c) := by sorry
