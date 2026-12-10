-- Prove2me | Theorems.hex_f4.hex_ff.Thm_GlobalTheory_IwLevel_quotGlobal_holds
-- name    : GlobalTheory.IwLevel.quotGlobal_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:59:09.251553+00:00
-- url     : https://prove2.me/theorems/f4ff1ebb-81df-52e4-bea8-5def50c9ecc7
-- title:
--   Iw Level: quot Global holds
-- statement:
--   The Iw Level construction uses the quot Global holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotGlobalHolds.lean#L22-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotGlobalHolds.lean#L22-L48

import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_1d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_QuotientIsAbelianSchemeOfQuotientScheme
import Definitions.hex_02.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GlueSchemesOverOpensAlongCocycle
import Definitions.hex_05.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianQuotientAffineCoverStatement
import Definitions.hex_f4.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalQuotientTransitionIsomorphismsStatement
import Definitions.hex_68.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalQuotientTransitionCocycleStatement
import Definitions.hex_a4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGluedQuotientMapOfLocalQuotientsStatement
import Definitions.hex_fb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackGluedQuotientKernelPairOfCoverStatement
import Definitions.hex_62.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedQuotientMapFiniteFlatSurjectiveStatement
import Definitions.hex_f8.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOfChartsSurjectiveImageStatement
import Definitions.hex_ce.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotGlobalHolds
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IwLevel

theorem GlobalTheory.IwLevel.quotGlobal_holds : QuotGlobal := by sorry
