-- Prove2me | Theorems.hex_e8.hex_a9.Thm_GlobalTheory_RunIn_semilinear_eq_zero_of_span_smul
-- name    : GlobalTheory.RunIn.semilinear_eq_zero_of_span_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:43:47.592371+00:00
-- url     : https://prove2.me/theorems/e8a9c537-e7f3-57c3-9bd3-a8303f7676df
-- title:
--   Run In: semilinear eq zero of span smul
-- statement:
--   The Run In construction uses the semilinear eq zero of span smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ScaledThetaLatticeGeneratorsNoCommonZero.lean#L19-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ScaledThetaLatticeGeneratorsNoCommonZero.lean#L19-L32

import Mathlib
import Definitions.hex_eb.hex_84.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_SWEqSOf
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_14.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightFloorInequalities
import Definitions.hex_93.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightsBelow
import Definitions.hex_1a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HalfLevelGeneratorNorm
import Definitions.hex_f1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaGeneratorsNoCommonZeroOfChartIndependence
import Definitions.hex_fb.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NoCommonZeroOfReadings
import Definitions.hex_9a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ScaledThetaLatticeGeneratorsNoCommonZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.L2.Pj GlobalTheory.RunIn ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.RunIn

theorem GlobalTheory.RunIn.semilinear_eq_zero_of_span_smul {O K L M ι : Type} [CommRing O] [Field K] [Field L] [Algebra O K]
    [AddCommGroup M] [Module K M] [Module O M] [IsScalarTower O K M] (σ : K →+* L) (φ : M →ₛₗ[σ] L)
    (w : ι → M) (hw : ∀ i, φ (w i) = 0) (s : O) (hs : algebraMap O K s ≠ 0) (f : M)
    (hf : s • f ∈ Submodule.span O (Set.range w)) : φ f = 0 := by sorry
