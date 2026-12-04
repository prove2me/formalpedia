-- Prove2me | Theorems.hex_dc.hex_c3.Thm_GlobalTheory_CompanionTheory_OmCechDelta_app_res_nat
-- name    : GlobalTheory.CompanionTheory.OmCechDelta.app_res_nat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:17:27.664712+00:00
-- url     : https://prove2.me/theorems/dcc3daec-13f7-55c2-bd2b-25de62fbfc50
-- title:
--   Om Cech Delta: app res nat
-- statement:
--   The Om Cech Delta construction uses the app res nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechShortExactPullCompat.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechShortExactPullCompat.lean#L8-L11

import Mathlib
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_f3.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechShortExactPullCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits GroundTheory.Arith.SchemeCoh GlobalTheory.SheafPull CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Cech
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OmCechDelta

theorem GlobalTheory.CompanionTheory.OmCechDelta.app_res_nat {X : TopCat.{0}} {Q Q₂ : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{0}} (a : Q ⟶ Q₂)
    {A B : Opens X} (h : A ≤ B) (x : Q.obj (op B)) :
    a.app (op A) (res Q h x) = res Q₂ h (a.app (op B) x) := by sorry
