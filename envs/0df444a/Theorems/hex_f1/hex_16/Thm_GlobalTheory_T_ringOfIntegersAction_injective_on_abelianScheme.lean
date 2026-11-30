-- Prove2me | Theorems.hex_f1.hex_16.Thm_GlobalTheory_T_ringOfIntegersAction_injective_on_abelianScheme
-- name    : GlobalTheory.T.ringOfIntegersAction_injective_on_abelianScheme
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:52:35.268335+00:00
-- url     : https://prove2.me/theorems/f116c0a9-3939-41d4-8c9e-156eabb52938
-- title:
--   T: ring Of Integers Action injective on abelian Scheme
-- statement:
--   The T construction uses the ring Of Integers Action injective on abelian Scheme property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/RingOfIntegersActionInjectiveOnAbelianSchemeStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/RingOfIntegersActionInjectiveOnAbelianSchemeStatement.lean#L12-L13

import Mathlib
import Definitions.hex_29.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RingOfIntegersActionInjectiveOnAbelianScheme
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RingOfIntegersActionInjectiveOnAbelianSchemeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ringOfIntegersAction_injective_on_abelianScheme : Out.Laws → ∀ (E : Type) [Field E] [NumberField E] (K : Type) [Field K] [NumberField K] (P : Out.PolAV (Sp (𝓞 K))) (act : OAct (𝓞 E) P.A), 1 ≤ P.g → Function.Injective act.act := by sorry
