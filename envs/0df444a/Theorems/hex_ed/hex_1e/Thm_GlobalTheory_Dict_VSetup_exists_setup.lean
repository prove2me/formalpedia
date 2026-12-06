-- Prove2me | Theorems.hex_ed.hex_1e.Thm_GlobalTheory_Dict_VSetup_exists_setup
-- name    : GlobalTheory.Dict.VSetup.exists_setup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T12:13:23.354502+00:00
-- url     : https://prove2.me/theorems/ed1e757a-a21a-5b8d-9081-ba6e202b3834
-- title:
--   VSetup: exists setup
-- statement:
--   The VSetup construction uses the exists setup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsAnalyticDataUnitFrameFramedPoint.lean#L69-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsAnalyticDataUnitFrameFramedPoint.lean#L69-L97

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_FlatMemLatIffStdLat
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_68.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_QuadraticCoefficientForms
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_59.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLetterRowWeightDictionaryStatement
import Definitions.hex_60.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FramedPointGeneratorIsThetaLevelOneStatement
import Definitions.hex_31.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnalyticFibreUnitFrameUniformisationStatement
import Definitions.hex_e2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UniformisationComponentLatticesMarkingsStatement
import Definitions.hex_39.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProdLevelOneThetaEqVacuumThetaStatement
import Definitions.hex_bd.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAnalyticDataUnitFrameFramedPoint
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.VSetup

theorem GlobalTheory.Dict.VSetup.exists_setup : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r), GoodEmb c σ → IsUnf U → 1 ≤ r → ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), Dom a n → ∀ k (x : (U.X k).dom), IsUnitFr (U.X k) x.1 → letI : Algebra c.F ℂ := σ.toAlgebra; ∃ (W : UW U) (Dc : Dic Dw c σ (U.X k) W.g Dw.p n a) (A : AnFib (U.X k) Dc.bas Dc.idx W.e x.1 (U.X k).Λ (unC U k x)) (θ : (Fin W.g → ℂ) → ℂ) (v : TF n W.g) (κ : ℂ), Dc.e = W.e ∧ W.g = fdeg E * r ∧ (H.w0 : E) + cc (H.w0 : E) = 1 ∧ SelfD (U.X k) (U.X k).Λ ∧ IsMark l (U.X k).Λ (W.mark k) ∧ A.Marked (W.mark k) ∧ A.Reads 1 (unC U k x).s θ ∧ IsTheta1 (U.X k) Dc.bas Dc.idx (H.w0 : E) x.1 (U.X k).Λ θ ∧ MeanOne (U.X k) Dc.bas Dc.idx x.1 (U.X k).Λ θ ∧ IsVac (U.X k) Dc.bas (H.w0 : E) (tens (stdL E n) (U.X k).Λ) v ∧ ∀ z : Fin n → Fin W.g → ℂ, ∏ b, θ (z b) = κ * thA (U.X k) Dc.bas Dc.idx v x.1 z := by sorry
