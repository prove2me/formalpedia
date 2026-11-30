-- Prove2me | Theorems.hex_f6.hex_a3.Thm_P2M_GlobalTheory_HTLift_push_comp__7f43e053b29a
-- name    : P2M_GlobalTheory_HTLift_push_comp__7f43e053b29a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T23:28:21.876288+00:00
-- url     : https://prove2.me/theorems/f6a3b996-3562-52cb-8164-32b2e443dc75
-- title:
--   P2 M Global Theory HTLift push comp  7f43e053b29a: P2 M Global Theory HTLift push comp  7f43e053b29a
-- statement:
--   The P2 M Global Theory HTLift push comp  7f43e053b29a construction uses the P2 M Global Theory HTLift push comp  7f43e053b29a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHarrisTaylorObjectOfLevelLift.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHarrisTaylorObjectOfLevelLift.lean#L15-L20

import Mathlib
import Definitions.hex_b7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPosOfCoprime
import Definitions.hex_39.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectPullbackTer
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_c3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectOfLevelLift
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.HTLift
open GlobalTheory.SiegelPull

theorem P2M_GlobalTheory_HTLift_push_comp__7f43e053b29a {S S' : Scheme.{0}} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A'] {f : S' ⟶ S}
    {φ : A'.left ⟶ A.left} (h : IsGrpPullback A' A f φ) {α : A' ⟶ A'} {β : A ⟶ A}
    (hab : α.left ≫ φ = φ ≫ β.left) (T : Over S') (x : T ⟶ A') : pushHom h T (x ≫ α) = pushHom h T x ≫ β := by sorry

alias «GlobalTheory».«HTLift».«push_comp'» := P2M_GlobalTheory_HTLift_push_comp__7f43e053b29a
