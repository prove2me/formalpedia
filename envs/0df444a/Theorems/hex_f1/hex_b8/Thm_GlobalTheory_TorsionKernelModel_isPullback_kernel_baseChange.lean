-- Prove2me | Theorems.hex_f1.hex_b8.Thm_GlobalTheory_TorsionKernelModel_isPullback_kernel_baseChange
-- name    : GlobalTheory.TorsionKernelModel.isPullback_kernel_baseChange
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:04:47.988949+00:00
-- url     : https://prove2.me/theorems/f1b8f6ab-9a13-519a-94a0-8a3524fe385c
-- title:
--   Torsion Kernel Model: is Pullback kernel base Change
-- statement:
--   The Torsion Kernel Model construction uses the is Pullback kernel base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsAbelianSchemeModelOfIsogenyDedekind.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsAbelianSchemeModelOfIsogenyDedekind.lean#L43-L48

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_ef.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGoodModelOfIsogeny
import Definitions.hex_64.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGrpObjOfFlatClosed
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_26.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsAbelianSchemeModelOfIsogenyDedekind
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory
open GlobalTheory.TorsionKernelModel

theorem GlobalTheory.TorsionKernelModel.isPullback_kernel_baseChange {S S' : Scheme.{0}} (j : S' ⟶ S) {Z G H : Over S} [GrpObj H]
    {i : Z ⟶ G} {f : G ⟶ H} (h : IsPullback i (toUnit Z) f η[H]) :
    IsPullback ((Over.pullback j).map i) (toUnit _) ((Over.pullback j).map f) η[(Over.pullback j).obj H] := by sorry
