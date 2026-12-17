-- Prove2me | Theorems.hex_e5.hex_3a.Thm_GlobalTheory_AnPer_TaylorClause_isSep
-- name    : GlobalTheory.AnPer.TaylorClause.isSep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:14:49.844579+00:00
-- url     : https://prove2.me/theorems/e53ae7ba-bcc7-5d7e-94c9-f128a3ca58e6
-- title:
--   Taylor Clause: is Sep
-- statement:
--   The Taylor Clause construction uses the is Sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PTaylor0.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PTaylor0.lean#L24-L27

import Mathlib
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticChartsRealizationCompPointEq
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_74.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubRedMem
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndRelDimOfIsGrpPullback
import Definitions.hex_a3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRangeEqTopOfLiftSemi
import Definitions.hex_e0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentOfIsNilDP
import Definitions.hex_f6.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveCrystallineBaseChangeNilpotentThickeninStatement
import Definitions.hex_06.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PTaylor0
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AnPer
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AnPer GlobalTheory.AnPer.TaylorClause

theorem GlobalTheory.AnPer.TaylorClause.isSep {R : Type} [CommRing R] (A : Over (Sp R)) [GrpObj A] (h : IsAbelianScheme A) : A.left.IsSeparated := by sorry
