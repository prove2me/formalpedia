-- Prove2me | Theorems.hex_fb.hex_80.Thm_GlobalTheory_ArcCM_SplitLat_eq_zero_of_rank_one
-- name    : GlobalTheory.ArcCM.SplitLat.eq_zero_of_rank_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:26:35.529504+00:00
-- url     : https://prove2.me/theorems/fb806de0-7c0a-577c-a226-458dd8a3ec92
-- title:
--   Split Lat: eq zero of rank one
-- statement:
--   The Split Lat construction uses the eq zero of rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsCmLatticeDataAbelianPartSplitPoint.lean#L224-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsCmLatticeDataAbelianPartSplitPoint.lean#L224-L252

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_8b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PrimAn
import Definitions.hex_28.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TraceMulConjIntIffMemOfMulDifferentEqOne
import Definitions.hex_67.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FinrankInt
import Definitions.hex_a8.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramePeriodsAlongIsotropicFlowAndBlockChange
import Definitions.hex_b1.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicIndexSums
import Definitions.hex_6d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCmLatticeDataAbelianPartSplitPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcCM GlobalTheory.ArcCM.SplitLat
open GlobalTheory.CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
omit [IsCMField E]

theorem GlobalTheory.ArcCM.SplitLat.eq_zero_of_rank_one {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [Module (𝓞 E) X]
    (hrk : Module.finrank (𝓞 E) X = 1) (ξ : Module.Dual ℤ X) (hξ : ξ ≠ 0) {y : X} (hy : ∀ b : 𝓞 E, ξ (b • y) = 0) :
    y = 0 := by sorry
