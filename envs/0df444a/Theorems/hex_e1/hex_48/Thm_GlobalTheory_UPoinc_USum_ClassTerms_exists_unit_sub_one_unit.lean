-- Prove2me | Theorems.hex_e1.hex_48.Thm_GlobalTheory_UPoinc_USum_ClassTerms_exists_unit_sub_one_unit
-- name    : GlobalTheory.UPoinc.USum.ClassTerms.exists_unit_sub_one_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:01:24.482532+00:00
-- url     : https://prove2.me/theorems/e148bde1-da03-5d7d-8f40-f56264258be6
-- title:
--   Class Terms: exists unit sub one unit
-- statement:
--   The Class Terms construction uses the exists unit sub one unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeClassSumsOfTermsPrescribedNorms.lean#L26-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeClassSumsOfTermsPrescribedNorms.lean#L26-L50

import Mathlib
import Definitions.hex_14.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenLab
import Definitions.hex_16.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeClassSumsOfTermsPrescribedNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc.USum
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.USum GlobalTheory.UPoinc.USum.ClassTerms

theorem GlobalTheory.UPoinc.USum.ClassTerms.exists_unit_sub_one_unit (p : ℕ) [Fact p.Prime] :
    ∃ u : PadicAlgCl p, ‖u‖ = 1 ∧ ‖u - 1‖ = 1 := by sorry
