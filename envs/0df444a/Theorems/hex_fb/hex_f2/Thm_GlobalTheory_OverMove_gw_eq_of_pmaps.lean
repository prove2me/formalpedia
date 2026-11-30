-- Prove2me | Theorems.hex_fb.hex_f2.Thm_GlobalTheory_OverMove_gw_eq_of_pmaps
-- name    : GlobalTheory.OverMove.gw_eq_of_pmaps
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:09:34.809061+00:00
-- url     : https://prove2.me/theorems/fbf214cd-b3a7-4676-bf6b-b0da9e356d10
-- title:
--   Over Move: gw eq of pmaps
-- statement:
--   The Over Move construction uses the gw eq of pmaps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsLevMoveOfFrOver.lean#L31-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsLevMoveOfFrOver.lean#L31-L50

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_63.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitive
import Definitions.hex_fc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SabMapEqOfLevelEq
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_0f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsLevMoveOfFrOver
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.OverMove
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'}

theorem GlobalTheory.OverMove.gw_eq_of_pmaps {S S₀ : Scheme.{0}} (hL : L.IsLB) (hL' : L'.IsLB) (p : X' ⟶ S) (e : S ⟶ X') (he : e ≫ p = 𝟙 _)
    (hp : Function.Surjective p.appTop.hom) {F₁ F₂ : X' ⟶ X} (hF : F₁ = F₂)
    {w₁ : LB.Iso L' (L.pull F₁)} {w₂ : LB.Iso L' (L.pull F₂)} (g₁ : PGen w₁) (g₂ : PGen w₂) {e₀ : S₀ ⟶ X}
    {a : LB.Gen (L'.pull e)} {t : LB.Gen (L.pull e₀)} {h₁ h₂ : S ⟶ S₀} (hh : h₁ = h₂)
    (m₁ : PMaps w₁ (K := PUnit) (fun _ => e) (fun _ => e₀) (fun _ => 1) a t h₁)
    (m₂ : PMaps w₂ (K := PUnit) (fun _ => e) (fun _ => e₀) (fun _ => 1) a t h₂)
    {Z : Scheme.{0}} (f : Z ⟶ X') (z : Z) (j : L.ι) (k : L'.ι) : gw w₁ f z j k = gw w₂ f z j k := by sorry
