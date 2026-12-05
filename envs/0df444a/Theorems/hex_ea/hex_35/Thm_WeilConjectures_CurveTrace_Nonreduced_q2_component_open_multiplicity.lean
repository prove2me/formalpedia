-- Prove2me | Theorems.hex_ea.hex_35.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_component_open_multiplicity
-- name    : WeilConjectures.CurveTrace.Nonreduced.q2_component_open_multiplicity
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:07.683416+00:00
-- url     : https://prove2.me/theorems/ea355fd6-7909-523d-a2af-1594a9988750
-- title:
--   A nonempty open in one irreducible component has one component with the same generic multiplicity
-- statement:
--   Let $X$ be a scheme, $i$ an irreducible component and $U\subset X$ a nonempty open contained in $i$. Then $U$ has exactly one irreducible component, and its generic multiplicity (length of the local ring at the generic point) equals that of $i$ in $X$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3.3 and Lemma 1.1.4, pp. 306–307. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_b2.Def_WeilConjectures_CurveTrace_CurveTraceGenericMultiplicities

open WeilConjectures WeilConjectures.CurveTrace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Topology

theorem WeilConjectures.CurveTrace.Nonreduced.q2_component_open_multiplicity {X : Scheme.{0}}
    (i : irreducibleComponents X) (U : X.Opens) (hU : (U : Set X).Nonempty)
    (hSub : (U : Set X) ⊆ (i : Set X)) :
    Nonempty (irreducibleComponents U.toScheme) ∧ Subsingleton (irreducibleComponents U.toScheme) ∧
      ∀ r : irreducibleComponents U.toScheme,
        genericMultiplicity U.toScheme r = genericMultiplicity X i := by sorry
