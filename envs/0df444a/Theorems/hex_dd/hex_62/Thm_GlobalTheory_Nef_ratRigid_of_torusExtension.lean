-- Prove2me | Theorems.hex_dd.hex_62.Thm_GlobalTheory_Nef_ratRigid_of_torusExtension
-- name    : GlobalTheory.Nef.ratRigid_of_torusExtension
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:44:58.785042+00:00
-- url     : https://prove2.me/theorems/dd62cff8-23d2-5067-9562-52b0d42a6741
-- title:
--   Nef: rat Rigid of torus Extension
-- statement:
--   The Nef construction uses the rat Rigid of torus Extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSquaringPathsRigidOfTorusExtension.lean#L69-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSquaringPathsRigidOfTorusExtension.lean#L69-L108

import Mathlib
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
import Definitions.hex_8b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalSquaringPathsBaseChangeAndHomStatement
import Definitions.hex_83.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSquaringPathsRigidOfProperCharZeroStatement
import Definitions.hex_46.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecInjectiveRingMapCancellationStatement
import Definitions.hex_ac.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusRationalSquaringPathsRigidCharZeroStatement
import Definitions.hex_ce.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSquaringPathsRigidOfTorusExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.NeronCurve GlobalTheory.Nef
open GlobalTheory.Twist (resM)
open scoped CategoryTheory.Obj RatFunc
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Nef
open TorExt

theorem GlobalTheory.Nef.ratRigid_of_torusExtension : ∀ (Ω : Type) [Field Ω] [CharZero Ω] (G : Over (Sp Ω)) [GrpObj G],
    Nonempty (TorusExtension G) → RatRigid G (𝟙 (Sp Ω)) := by sorry
