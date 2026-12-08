-- Prove2me | Theorems.hex_e3.hex_fe.Thm_GlobalTheory_ArchInputs_gaps_all
-- name    : GlobalTheory.ArchInputs.gaps_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:10:48.231483+00:00
-- url     : https://prove2.me/theorems/e3fe6e9f-2c6c-52b2-be2f-9c040150f9f4
-- title:
--   Arch Inputs: gaps all
-- statement:
--   The Arch Inputs construction uses the gaps all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ValAtAlgebraMap.lean#L108-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ValAtAlgebraMap.lean#L108-L162

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_40.hex_b7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_KerExistsStatement
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_29.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_JInjRdOf
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_c5.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CurvNumStatementPf
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_fa.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RunWeightDom
import Definitions.hex_4c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MarginsOfGaps
import Definitions.hex_3c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsBaseEmbeddingReadingForms
import Definitions.hex_67.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsHomogeneousAevalEqZero
import Definitions.hex_d0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemSpanCuspReadingsIffComponents
import Definitions.hex_15.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ComponentModelWeightDimensionDictionary
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ValAtAlgebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
noncomputable section
open GlobalTheory GlobalTheory.ArchInputs
open ReciprocityTheory.ChartRestriction.G.I2 (phiFD PT)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.ArchInputs.gaps_all (X : Data E r) (L G : Wt X.Ψ r) (T : ℕ) (hL : IsStrictDom X L)
    (h : ∀ τ : X.Ψ, (∀ a b : Fin r, (b : ℕ) = a + 1 → (b : ℕ) ≠ X.p0 → G τ b + 2 * (L τ a - L τ b) ≤ G τ a) ∧
      ∀ a b : Fin r, (a : ℕ) < X.p0 → X.p0 ≤ (b : ℕ) → 19 * (T : ℤ) ≤ 10 * (L τ b - L τ a) ∧
        2 * (L τ ⟨r - 1, by have := a.2; omega⟩ - L τ ⟨0, by have := a.2; omega⟩) ≤
          G τ ⟨r - 1, by have := a.2; omega⟩ - G τ ⟨0, by have := a.2; omega⟩) :
    (∀ τ (a b : Fin r), a ≤ b → ((b : ℕ) < X.p0 ∨ X.p0 ≤ (a : ℕ)) → G τ b ≤ G τ a) ∧
    (∀ τ (a b : Fin r), (a : ℕ) < X.p0 → X.p0 ≤ (b : ℕ) → 19 / 5 * (T : ℝ) ≤ ((G τ b : ℤ) : ℝ) - ((G τ a : ℤ) : ℝ) ∧
      19 / 10 * (T : ℝ) ≤ ((L τ b : ℤ) : ℝ) - ((L τ a : ℤ) : ℝ)) ∧
    ∀ s : ℝ, 0 ≤ s → s ≤ T → IsDominantR X fun τ a =>
      (G τ a : ℝ) - s * (de2W X τ a : ℝ) - 2 * (1 / 4) * (L τ a : ℝ) := by sorry
