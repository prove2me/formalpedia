-- Prove2me | Theorems.hex_fc.hex_eb.Thm_GlobalTheory_ClosedGlue_restrict_app_eq_zero_iff
-- name    : GlobalTheory.ClosedGlue.restrict_app_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:37:29.790121+00:00
-- url     : https://prove2.me/theorems/fceb42a5-39c1-4e1e-a33d-c26da6819f19
-- title:
--   Closed Glue: restrict app eq zero iff
-- statement:
--   The Closed Glue construction uses the restrict app eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedSubschemeGlueLocalCondition.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedSubschemeGlueLocalCondition.lean#L25-L28

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_65.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowKillsOnCompactOfLocalStatement
import Definitions.hex_80.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulAppEqZeroNearOfRepresentedStatement
import Definitions.hex_7e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubschemeGlueLocalCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ClosedGlue
open Scheme TopologicalSpace

theorem GlobalTheory.ClosedGlue.restrict_app_eq_zero_iff {T S : Scheme.{0}} (f : T ⟶ S) (U : S.Opens) (V : U.toScheme.Opens)
    (a : Γ(S, U.ι ''ᵁ V)) : ((f ∣_ U).app V).hom a = 0 ↔ (f.app (U.ι ''ᵁ V)).hom a = 0 := by sorry
