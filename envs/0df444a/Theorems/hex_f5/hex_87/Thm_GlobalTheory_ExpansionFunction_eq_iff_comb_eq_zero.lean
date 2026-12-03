-- Prove2me | Theorems.hex_f5.hex_87.Thm_GlobalTheory_ExpansionFunction_eq_iff_comb_eq_zero
-- name    : GlobalTheory.ExpansionFunction.eq_iff_comb_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:08:15.529218+00:00
-- url     : https://prove2.me/theorems/f587c71e-4367-5609-bf39-d5d3b340b3e2
-- title:
--   Expansion Function: eq iff comb eq zero
-- statement:
--   The Expansion Function construction uses the eq iff comb eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UniformisationEqIffExpansionEq.lean#L21-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UniformisationEqIffExpansionEq.lean#L21-L65

import Mathlib
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_1b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombEqZeroIffExpansionCombEqZero
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEqIffExpansionEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.ExpansionFunction
open FieldBaseChange

theorem GlobalTheory.ExpansionFunction.eq_iff_comb_eq_zero {R : Type} [CommRing R] [IsDomain R] {X Y Y' : Scheme.{0}} {L : LB X} (hL : L.IsLB)
    {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {φ' : K → (Y' ⟶ X)} {ε : K → ℤ}
    (π : Y ⟶ Spec (CommRingCat.of R)) (π' : Y' ⟶ Spec (CommRingCat.of (FractionRing R))) {p : Y' ⟶ Y}
    (hp : p ≫ π = π' ≫ jK R) (hφ : ∀ k, φ' k = p ≫ φ k) (hinj : ∀ W : Y.Opens, Function.Injective (p.app W))
    (π₀ : Y' ⟶ Spec (CommRingCat.of R)) (h₀ : π₀ = π' ≫ jK R)
    {s s' : LB.Sec (LB.LinComb L φ' ε)} {σ σ' : LB.Sec (LB.LinComb L φ ε)} {r r' : R} (hr : r ≠ 0) (hr' : r' ≠ 0)
    (H : GeneratorPullback.SecScal L φ' ε s φ ε σ p (scal π₀ r)) (H' : GeneratorPullback.SecScal L φ' ε s' φ ε σ' p (scal π₀ r')) :
    s = s' ↔ ∀ j, ∑ i : Fin 2, resTop _ (scal π (![r', -r] i)) * (![σ, σ'] i).f j = 0 := by sorry
