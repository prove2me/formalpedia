-- Prove2me | Theorems.hex_f9.hex_9e.Thm_WeilConjectures_Homological_openProperExchange_shiftCompat
-- name    : WeilConjectures.Homological.openProperExchange_shiftCompat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:04:29.309153+00:00
-- url     : https://prove2.me/theorems/f99e751b-7129-52da-bbc8-8d8b7fb699b8
-- title:
--   The open-proper exchange is compatible with the shift step
-- statement:
--   The global open-proper exchange $k_!^+Rr_*j_!^+\to Rg_*(jj_P)^+_!$ (`openProperExchange`, the transpose of the inverse of `lerayOpenRestrict` under $j_{V!}\dashv j_V^*$) is compatible with the shift steps.
--   A *shift step* for a functor $F$ between derived categories (`ShiftStep F`) is a natural isomorphism $F(K[1])\cong F(K)[1]$; for right derived functors it is `rfShift`, and for a functor commuting with shifts it is `ShiftStep.ofCommShift`. A natural transformation $\tau:F\to G$ is *compatible* with steps $\sigma$, $\sigma'$ (`ShiftStep.Compat`) when $\sigma'\circ\tau_{K[1]}=\tau_K[1]\circ\sigma$ for all $K$ (`CompatAt` at one object). `singleRead σ n m` is the resulting identification $H^{n+m}F(A[-n])\cong H^mF(A[0])$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.5 (5.1.5.2), p. 215; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), p. 21, (2.1.1), pp. 38–39, and (2.2.7), pp. 45–46; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.22.1 (tag 015M), p. 74, and Lemma 13.14.16 (tag 05T2), p. 53. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6f.hex_35.Def_WeilConjectures_Etale_OpenProperExchange_OpenProperDerivedExchange
import Definitions.hex_91.hex_33.Def_WeilConjectures_Homological_ShiftStep_ShiftStep

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus rfShift)


set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayExchange

theorem WeilConjectures.Homological.openProperExchange_shiftCompat {U P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V)
    (g : X ⟶ Y) (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV) (j : U ⟶ P) [IsOpenImmersion j] :
    ShiftStep.Compat (ShiftStep.comp (ShiftStep.id _) (ShiftStep.comp (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek j))) (rfShift (smallEtalePushforward r))) (ShiftStep.ofCommShift (pullPlus (shriek jV))))) (ShiftStep.comp (ShiftStep.id _) (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek (j ≫ jP)))) (rfShift (smallEtalePushforward g))))
      (WeilConjectures.Etale.OpenProperExchange.openProperExchange jP r g jV H j (𝟭 (DerivedCategory.Plus (SmallEtaleAbelianSheaf U)))) := by sorry
