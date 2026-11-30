-- Prove2me | Theorems.hex_dc.hex_92.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_resCGram_eq_711e4c69f012
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_resCGram_eq_711e4c69f012
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:04:22.480385+00:00
-- url     : https://prove2.me/theorems/dc92ec42-7afa-5b06-9987-d19979dcc5f7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Real Gram Comparison res CGram eq 711e4c69f012: P2 M Ground Theory Heights  Heights Hilbert Samuel Real Gram Comparison res CGram eq 711e4c69f012
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Real Gram Comparison res CGram eq 711e4c69f012 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Real Gram Comparison res CGram eq 711e4c69f012 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRealGramComparison.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRealGramComparison.lean#L35-L38

import Mathlib
import Definitions.hex_7c.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRealGramComparison
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionSup
import Definitions.hex_f4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymGram
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_44.hex_1d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStB
import Definitions.hex_74.hex_93.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_BergmanDerivSt
import Definitions.hex_e7.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRealGramComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.RealGramComparison
open MvPolynomial MeasureTheory Filter Asymptotics Module ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder ComplexConjugate Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_resCGram_eq_711e4c69f012 (d : HSMDatum D Ω κ) (n : ℕ) {r : ℕ} (b : Fin r → MvPolynomial (Ix κ) ℚ) :
    resCGram d n b = (dVGram d n b).transpose := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RealGramComparison».«resCGram_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_resCGram_eq_711e4c69f012
