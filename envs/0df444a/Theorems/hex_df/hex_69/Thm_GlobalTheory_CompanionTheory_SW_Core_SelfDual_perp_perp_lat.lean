-- Prove2me | Theorems.hex_df.hex_69.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_perp_perp_lat
-- name    : GlobalTheory.CompanionTheory.SW.Core.SelfDual.perp_perp_lat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:35:40.974647+00:00
-- url     : https://prove2.me/theorems/df69f569-d3c7-5ba1-b03d-2e27184d27ff
-- title:
--   Self Dual: perp perp lat
-- statement:
--   The Self Dual construction uses the perp perp lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/AdelesSelfDual.lean#L265-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/AdelesSelfDual.lean#L265-L279

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_0f.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureScalingStatement
import Definitions.hex_5b.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AnnihilatorOfAnnihilatorLeStatement
import Definitions.hex_64.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHI
import Definitions.hex_ee.hex_a6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups nonZeroDivisors Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.SelfDual
variable (F : Type) [Field F] [NumberField F]
variable {F}
variable {ψ : AddChar (A F) ℂ}

theorem GlobalTheory.CompanionTheory.SW.Core.SelfDual.perp_perp_lat (hψ : IsStdChar F ψ) {c : F} (hc : c ≠ 0) :
    perp (fun x y => ψ (x * y)) (perp (fun x y => ψ (x * y)) (lat c : Set (A F))) ⊆
      (lat c : Set (A F)) := by sorry
