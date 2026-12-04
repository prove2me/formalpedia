-- Prove2me | Theorems.hex_f3.hex_2b.Thm_GlobalTheory_UU_KModel_two_torsion
-- name    : GlobalTheory.UU.KModel.two_torsion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:08:36.672352+00:00
-- url     : https://prove2.me/theorems/f32b9be2-918e-5db0-8e1d-3495a2e4e0d5
-- title:
--   KModel: two torsion
-- statement:
--   The KModel construction uses the two torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Uniformization/InKLbPowIffPowEqOne.lean#L121-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Uniformization/InKLbPowIffPowEqOne.lean#L121-L128

import Mathlib
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_8f.hex_9c.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_NoUnifOfZeroMatrix
import Definitions.hex_24.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_InKLbPowIffPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.KModel
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] {L : LB B.left} {T : Over S}

theorem GlobalTheory.UU.KModel.two_torsion (H : TorusAlgebraic) (h : KerPowSt) :
    ∃ (P : PolAV (Sp ℂ)) (x : 𝟙_ (Over (Sp ℂ)) ⟶ P.A), P.g = 1 ∧
      ¬ InK P.A P.L x ∧ InK P.A (lbPow P.L 2) x ∧ ¬ InK P.A (lbPow P.L 3) x := by sorry
