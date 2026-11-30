-- Prove2me | Theorems.hex_f4.hex_c9.Thm_GlobalTheory_CompanionTheory_SW_CoefTheta_thTerm_shift
-- name    : GlobalTheory.CompanionTheory.SW.CoefTheta.thTerm_shift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:18:31.404048+00:00
-- url     : https://prove2.me/theorems/f4c965e0-b742-5849-9684-3b8a730e8f37
-- title:
--   Coef Theta: th Term shift
-- statement:
--   The Coef Theta construction uses the th Term shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RealQuadraticFormLemma.lean#L165-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RealQuadraticFormLemma.lean#L165-L187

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

theorem GlobalTheory.CompanionTheory.SW.CoefTheta.thTerm_shift {B : Matrix ι ι F} {ρ : InfinitePlace F → (F →+* ℝ)}
    (P : InfinitePlace F → Matrix ι ι ℝ) {gf : Matrix ι ι (A F)}
    {gi : InfinitePlace F → Matrix ι ι ℝ} (hO : IsOrth B ρ gf gi) (φ : (ι → A F) → ℂ)
    (x : InfinitePlace F → ℝ) (z : ι → F) :
    thTerm B ρ P gf gi φ (fun w => (x w : ℂ) + Complex.I) z =
      ph ρ (qf (1 / 2 : F) B z) x * thTerm B ρ P gf gi φ (fun _ => Complex.I) z := by sorry
