-- Prove2me | Theorems.hex_e9.hex_15.Thm_GlobalTheory_PureTypeModel_exists_period_both_types
-- name    : GlobalTheory.PureTypeModel.exists_period_both_types
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:52:28.424099+00:00
-- url     : https://prove2.me/theorems/e9158b2c-6eb3-4542-8953-5ac241adcbe7
-- title:
--   Pure Type Model: exists period both types
-- statement:
--   The Pure Type Model construction uses the exists period both types property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/EqZeroOfOppositeSign.lean#L234-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/EqZeroOfOppositeSign.lean#L234-L307

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_EqZeroOfOppositeSign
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

theorem GlobalTheory.PureTypeModel.exists_period_both_types (H : Host E) : ∃ (g : ℕ) (ty : Fin g → (E →+* ℂ))
    (Pe : (hypDatum H).La →+ (Fin g → ℂ)) (hP : IsPeriod (hypDatum H) ty Pe), IsTypeFn H 1 1 ty ∧
    ∀ ε : ℤˣ, lat hP (((ε : ℤ) : ℂ) * H.rt0) ≠ ⊥ := by sorry
