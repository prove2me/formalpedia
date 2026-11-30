-- Prove2me | Theorems.hex_ee.hex_d3.Thm_GlobalTheory_PureTypeModel_isPeriod_of_coord
-- name    : GlobalTheory.PureTypeModel.isPeriod_of_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:03:25.063731+00:00
-- url     : https://prove2.me/theorems/eed32812-b61b-4783-9822-90c5d82dbd7a
-- title:
--   Pure Type Model: is Period of coord
-- statement:
--   The Pure Type Model construction uses the is Period of coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/EqZeroOfOppositeSign.lean#L146-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/EqZeroOfOppositeSign.lean#L146-L204

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_EqZeroOfOppositeSign
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PureTypeModel
open PureType
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
open HostModel PeriodNonempty
open scoped TensorProduct

theorem GlobalTheory.PureTypeModel.isPeriod_of_coord (D : Datum H) {g : ℕ} (ty : Fin g → (E →+* ℂ)) (J : ℝ ⊗[ℤ] D.La →ₗ[ℝ] ℝ ⊗[ℤ] D.La)
    (hinv : ∀ x y, D.EF.baseChange ℝ (J x) (J y) = D.EF.baseChange ℝ x y)
    (hpos : ∀ x, x ≠ 0 → 0 < D.EF.baseChange ℝ (J x) x) (e : (ℝ ⊗[ℤ] D.La) ≃ₗ[ℝ] (Fin g → ℂ))
    (heJ : ∀ v, e (J v) = Complex.I • e v) (heρ : ∀ (a : 𝓞 E) x i, e (1 ⊗ₜ (a • x)) i = ty i (a : E) * e (1 ⊗ₜ x) i) :
    ∃ P : D.La →+ (Fin g → ℂ), IsPeriod D ty P ∧ ∀ x, P x = e (1 ⊗ₜ x) := by sorry
