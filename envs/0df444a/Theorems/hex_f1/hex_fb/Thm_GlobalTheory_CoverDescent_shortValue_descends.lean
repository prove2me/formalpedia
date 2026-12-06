-- Prove2me | Theorems.hex_f1.hex_fb.Thm_GlobalTheory_CoverDescent_shortValue_descends
-- name    : GlobalTheory.CoverDescent.shortValue_descends
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:07:12.629791+00:00
-- url     : https://prove2.me/theorems/f1fbf622-6dca-5f3d-bf36-c117e26dbc15
-- title:
--   Cover Descent: short Value descends
-- statement:
--   The Cover Descent construction uses the short Value descends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/EvaluationLemmaForNablaLevels.lean#L151-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/EvaluationLemmaForNablaLevels.lean#L151-L237

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_d8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FaithfullyFlatPointsBaseChangeDescent
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_b6.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCoverStatement
import Definitions.hex_0a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoverMulShortThetaSeriesIndepOfFramedLiftStatement
import Definitions.hex_1c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueExistsUniqueNaturalOfLawsStatement
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_43.hex_37.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EvaluationLemmaForNablaLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CoverDescent

theorem GlobalTheory.CoverDescent.shortValue_descends : Laws → ChartIndepSt2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (n : ℕ) (d : DeltaDat Xo c n), EvalWD (K := d.c₂.F) (fun S _ _ => FrPt d.Xo₂ d.c₂ S) (fun φ y z => FrMap φ y z) → AllTest d.Xo₂ d.c₂ → @ToroidalLevelCompatibility E _ _ _ H Dw → d.IsLev → d.l₂.A = l.A → ∀ [StarRing (𝓞 E)], IsNab d.Xo₂ d.c₂ d.nab₂ → (∃ ph ψ x₀, d.PhiPin ph ψ x₀ ∧ d.PsiTie ψ) → ∀ (Λ : GenLat E n) (N : ℕ), Λ.Unimod → Λ.TrivAt d.l₂.M → Λ.LevOK N d.l₂.M → ∀ (a : (E →+* ℂ) × ℕ → ℕ) (P : MvPolynomial (LtN Dw n) d.c₂.F), P ∈ HHa Dw.mult n d.c₂.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i)) → ∀ (x0 : Fin n → Dw.La) (β : d.c₂.F), ∀ (p : TRing c.F) (y : FrPt Xo c p.R), ∃! u : p.R, ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra c.F k] [Algebra d.c₂.F k], (∀ a : c.F, algebraMap d.c₂.F k (d.eF a) = algebraMap c.F k a) → ∀ (χ : p.R →ₐ[c.F] k) (z : FrPt Xo c k) (z₂ : FrPt d.Xo₂ d.c₂ k), FrMap χ y z → FrOver d z₂ z → ∀ v, ShortValAt d.Xo₂ d.c₂ d.nab₂ (d.w x0) Λ β N P z₂ v → χ u = evR d.Xo₂ d.c₂ d.cδ z₂ * v := by sorry
