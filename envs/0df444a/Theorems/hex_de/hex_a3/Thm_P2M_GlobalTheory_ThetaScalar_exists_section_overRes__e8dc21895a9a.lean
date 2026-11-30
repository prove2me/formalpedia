-- Prove2me | Theorems.hex_de.hex_a3.Thm_P2M_GlobalTheory_ThetaScalar_exists_section_overRes__e8dc21895a9a
-- name    : P2M_GlobalTheory_ThetaScalar_exists_section_overRes__e8dc21895a9a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T19:43:26.215372+00:00
-- url     : https://prove2.me/theorems/dea36dfc-2e63-45ce-b7c0-65d5700eb9de
-- title:
--   P2 M Global Theory Theta Scalar exists section over Res  e8dc21895a9a: P2 M Global Theory Theta Scalar exists section over Res  e8dc21895a9a
-- statement:
--   The P2 M Global Theory Theta Scalar exists section over Res  e8dc21895a9a construction uses the P2 M Global Theory Theta Scalar exists section over Res  e8dc21895a9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorsionEqOneOfTranslationKeepsRatios.lean#L167-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorsionEqOneOfTranslationKeepsRatios.lean#L167-L171

import Mathlib
import Definitions.hex_bd.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SquareUnits
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaScalar
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
  ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic ReciprocityTheory.ChartRestriction.G.H1.SquareUnits
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ} {T : Over S}

theorem P2M_GlobalTheory_ThetaScalar_exists_section_overRes__e8dc21895a9a (T : Over S) : ∃ e : T ⟶ overRes (T := T) ⊤, e ≫ overResι ⊤ = 𝟙 T := by sorry

alias «GlobalTheory».«ThetaScalar».«exists_section_overResι» := P2M_GlobalTheory_ThetaScalar_exists_section_overRes__e8dc21895a9a
