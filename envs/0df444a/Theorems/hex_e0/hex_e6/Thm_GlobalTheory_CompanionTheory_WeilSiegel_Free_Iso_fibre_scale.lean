-- Prove2me | Theorems.hex_e0.hex_e6.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_Iso_fibre_scale
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.Free.Iso.fibre_scale
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:53:45.67643+00:00
-- url     : https://prove2.me/theorems/e0e6fc6e-c64d-5e71-a4ca-cb1f78fc6515
-- title:
--   Iso: fibre scale
-- statement:
--   The Iso construction uses the fibre scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelWeilFreeOfCongruentForm.lean#L71-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelWeilFreeOfCongruentForm.lean#L71-L93

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_c4.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfCongruentForm
import Definitions.hex_76.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeOfCongruentForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.SW.SWIsom
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.Free.Iso
variable {V X Y : Type} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace X]
  [TopologicalSpace X]
omit [BorelSpace V]

theorem GlobalTheory.CompanionTheory.WeilSiegel.Free.Iso.fibre_scale {μ : Measure V} {ν : Measure X} {f : V → Y} {ι : X → Y} {U : Set V}
    {B : Set X} {fib : X → Measure V} (a k r : ℝ≥0) (hr : r * k = a)
    (hfib : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsFibreFamily μ f ι U ν B fib) :
    Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsFibreFamily (a • μ) f ι U (k • ν) B (fun b => r • fib b) := by sorry
