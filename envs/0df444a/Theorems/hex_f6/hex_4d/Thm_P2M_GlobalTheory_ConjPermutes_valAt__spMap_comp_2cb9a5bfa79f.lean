-- Prove2me | Theorems.hex_f6.hex_4d.Thm_P2M_GlobalTheory_ConjPermutes_valAt__spMap_comp_2cb9a5bfa79f
-- name    : P2M_GlobalTheory_ConjPermutes_valAt__spMap_comp_2cb9a5bfa79f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:00:49.840291+00:00
-- url     : https://prove2.me/theorems/f64dd504-86e9-5dcd-9281-97f55a451330
-- title:
--   P2 M Global Theory Conj Permutes val At  sp Map comp 2cb9a5bfa79f: P2 M Global Theory Conj Permutes val At  sp Map comp 2cb9a5bfa79f
-- statement:
--   The P2 M Global Theory Conj Permutes val At  sp Map comp 2cb9a5bfa79f construction uses the P2 M Global Theory Conj Permutes val At  sp Map comp 2cb9a5bfa79f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPermPeriodSpacesComplexAut.lean#L63-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPermPeriodSpacesComplexAut.lean#L63-L70

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_3a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RegularFunctionConstOfFiniteValuesOnPeriodSpace
import Definitions.hex_e6.hex_70.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoeffFieldIdempotentCuttingPeriodSpacesStatement
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_0d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelOfSplitAndLevelCoeffExist
import Definitions.hex_96.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPermPeriodSpacesComplexAut
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ConjPermutes
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem P2M_GlobalTheory_ConjPermutes_valAt__spMap_comp_2cb9a5bfa79f {X : Scheme.{0}} (τ : ℂ →+* ℂ) (x : Sp ℂ ⟶ X) (f : Γ(X, ⊤)) :
    valAt' (spMap τ ≫ x) ⊤ f = τ (valAt' x ⊤ f) := by sorry

alias «GlobalTheory».«ConjPermutes».«valAt'_spMap_comp» := P2M_GlobalTheory_ConjPermutes_valAt__spMap_comp_2cb9a5bfa79f
