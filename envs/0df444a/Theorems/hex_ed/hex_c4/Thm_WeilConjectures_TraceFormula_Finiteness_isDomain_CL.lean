-- Prove2me | Theorems.hex_ed.hex_c4.Thm_WeilConjectures_TraceFormula_Finiteness_isDomain_CL
-- name    : WeilConjectures.TraceFormula.Finiteness.isDomain_CL
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:34:11.845155+00:00
-- url     : https://prove2.me/theorems/edc47b11-b25f-531e-94dd-2f8787b0735e
-- title:
--   The generic fibre of the chart is a domain
-- statement:
--   Under the hypotheses of `exists_isIntegral_CL`, `CL B0 C0` is a domain.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c1.hex_5b.Def_WeilConjectures_TraceFormula_FinitenessRadGenSpread

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open Polynomial TensorProduct
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] Polynomial.algebra
variable (B0 : Type) [CommRing B0] [IsDomain B0] (C0 : Type) [CommRing C0] [IsDomain C0]
  [Algebra B0[X] C0] [Algebra.Etale B0[X] C0]

theorem WeilConjectures.TraceFormula.Finiteness.isDomain_CL : IsDomain (CL B0 C0) := by sorry
