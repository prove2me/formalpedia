-- Prove2me | Theorems.hex_e8.hex_e3.Thm_GlobalTheory_LamF_Faithful_pow_eq_one_of_act
-- name    : GlobalTheory.LamF.Faithful.pow_eq_one_of_act
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:25:28.59911+00:00
-- url     : https://prove2.me/theorems/e8e3bbc3-d12d-5e63-8e1c-96634ffd442b
-- title:
--   Faithful: pow eq one of act
-- statement:
--   The Faithful construction uses the pow eq one of act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/RingOfIntegersActionInjectiveOnAbelianScheme.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/RingOfIntegersActionInjectiveOnAbelianScheme.lean#L29-L32

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_29.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RingOfIntegersActionInjectiveOnAbelianScheme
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
open GlobalTheory GlobalTheory.LamF GlobalTheory.LamF.Faithful
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {O : Type} [CommRing O]

theorem GlobalTheory.LamF.Faithful.pow_eq_one_of_act (act : OAct O G) {n : ℕ} (hn : act.act (n : O) = 1) {T : Over S} (x : T ⟶ G) :
    x ^ n = 1 := by sorry
