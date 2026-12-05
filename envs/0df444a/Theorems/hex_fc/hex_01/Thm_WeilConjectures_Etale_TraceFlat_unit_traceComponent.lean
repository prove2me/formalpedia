-- Prove2me | Theorems.hex_fc.hex_01.Thm_WeilConjectures_Etale_TraceFlat_unit_traceComponent
-- name    : WeilConjectures.Etale.TraceFlat.unit_traceComponent
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:32.056671+00:00
-- url     : https://prove2.me/theorems/fc01e0ab-3860-569c-8b7f-475fca8b51c2
-- title:
--   Each stalk component of the unit is the identity
-- statement:
--   For $f:X\to Y$ (universe $u$), a geometric point $s$ with algebraically closed field, $F$ on $Y_{ét}$ and a fibre point $t$ over $s$, the stalk at $s$ of the unit $F\to f_*f^{*}F$ followed by the component at $t$ is the identity of $F_s$.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f2.hex_d6.Def_WeilConjectures_Etale_TraceFlatWeightedStalk

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  {K : Type u} [Field K] [IsAlgClosed K]
variable (s : Spec (.of K) ⟶ Y)

@[reassoc]

theorem WeilConjectures.Etale.TraceFlat.unit_traceComponent (F : SmallEtaleAbelianSheaf Y) (t : FibPt f s) :
    (Scheme.pointSmallEtale s).sheafFiber.map
      ((smallEtalePullbackPushforwardAdjunction f).unit.app F) ≫
      traceComponent f s F t = 𝟙 _ := by sorry
