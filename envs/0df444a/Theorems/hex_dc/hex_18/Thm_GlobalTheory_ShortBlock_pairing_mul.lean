-- Prove2me | Theorems.hex_dc.hex_18.Thm_GlobalTheory_ShortBlock_pairing_mul
-- name    : GlobalTheory.ShortBlock.pairing_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:54:07.607081+00:00
-- url     : https://prove2.me/theorems/dc183f9c-40e5-502f-932e-267670f331a3
-- title:
--   Short Block: pairing mul
-- statement:
--   The Short Block construction uses the pairing mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ShortSeriesBlockProduct.lean#L214-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ShortSeriesBlockProduct.lean#L214-L230

import Mathlib
import Definitions.hex_68.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_BlockPolyLevelMove
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BlockHarmLevOfBlockHarm
import Definitions.hex_bd.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueExistsUniqueNaturalOfLaws
import Definitions.hex_9b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaSumEqOfWitnessesCommonAlgebra
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_4c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ShortSeriesBlockProduct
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
open GlobalTheory GlobalTheory.ShortBlock
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Over.cartesianMonoidalCategory
variable {T : Type} {r : T → ℕ} {n m : ℕ} {k : Type} [Field k]
variable {n₁ n₂ : ℕ}

theorem GlobalTheory.ShortBlock.pairing_mul {σ₁ σ₂ σ S : Type} [CommRing S] [Algebra k S] (f₁ : σ₁ → σ) (f₂ : σ₂ → σ)
    (G₁ : (σ₁ →₀ ℕ) → S) (G₂ : (σ₂ →₀ ℕ) → S) (G : (σ →₀ ℕ) → S)
    (hG : ∀ m₁ m₂, G (m₁.mapDomain f₁ + m₂.mapDomain f₂) = G₁ m₁ * G₂ m₂)
    (P₁ : MvPolynomial σ₁ k) (P₂ : MvPolynomial σ₂ k) :
    pairing G (rename f₁ P₁ * rename f₂ P₂) = pairing G₁ P₁ * pairing G₂ P₂ := by sorry
