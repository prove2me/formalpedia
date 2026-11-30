-- Prove2me | Theorems.hex_e7.hex_c5.Thm_GlobalTheory_CompanionTheory_SW_CoefTheta_ph_neg
-- name    : GlobalTheory.CompanionTheory.SW.CoefTheta.ph_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:18:37.734862+00:00
-- url     : https://prove2.me/theorems/e7c50afd-954d-5aa3-8a4e-ca138bc8847d
-- title:
--   Coef Theta: ph neg
-- statement:
--   The Coef Theta construction uses the ph neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RealQuadraticFormLemma.lean#L150-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RealQuadraticFormLemma.lean#L150-L154

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_c9.hex_33.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeFundamentalDomainVolumeStatement
import Definitions.hex_a1.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaAverageExpectedCountStatement
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_71.hex_cc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RealQuadraticFormLemma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.CoefTheta
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.SW.CoefTheta.ph_neg (ρ : InfinitePlace F → (F →+* ℝ)) (b : F) (x : InfinitePlace F → ℝ) :
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * ((∑ w, ρ w b * x w : ℝ) : ℂ)) = ph ρ (-b) x := by sorry
