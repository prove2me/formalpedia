-- Prove2me | Theorems.hex_ee.hex_34.Thm_P2M_GlobalTheory_DescGraded_c__f_ne_zero_4caabfda814d
-- name    : P2M_GlobalTheory_DescGraded_c__f_ne_zero_4caabfda814d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:07:49.385945+00:00
-- url     : https://prove2.me/theorems/ee34e0ea-9735-5b4b-9f1f-8343103ce79c
-- title:
--   P2 M Global Theory Desc Graded c  f ne zero 4caabfda814d: P2 M Global Theory Desc Graded c  f ne zero 4caabfda814d
-- statement:
--   The P2 M Global Theory Desc Graded c  f ne zero 4caabfda814d construction uses the P2 M Global Theory Desc Graded c  f ne zero 4caabfda814d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeDescentGradedFamilyNonzero.lean#L66-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeDescentGradedFamilyNonzero.lean#L66-L75

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_a3.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulMemCodimOneRegularChartStatement
import Definitions.hex_0e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallMemRegularChartIffHeightOnePrimesStatement
import Definitions.hex_81.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescentGradedFamilyNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.DescGraded

theorem P2M_GlobalTheory_DescGraded_c__f_ne_zero_4caabfda814d (σ : Setup) : σ.c₀ σ.f ≠ 0 := by sorry

alias «GlobalTheory».«DescGraded».«c₀_f_ne_zero» := P2M_GlobalTheory_DescGraded_c__f_ne_zero_4caabfda814d
