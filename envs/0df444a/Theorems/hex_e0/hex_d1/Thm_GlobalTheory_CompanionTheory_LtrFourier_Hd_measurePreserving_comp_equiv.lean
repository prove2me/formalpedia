-- Prove2me | Theorems.hex_e0.hex_d1.Thm_GlobalTheory_CompanionTheory_LtrFourier_Hd_measurePreserving_comp_equiv
-- name    : GlobalTheory.CompanionTheory.LtrFourier.Hd.measurePreserving_comp_equiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:06:52.364733+00:00
-- url     : https://prove2.me/theorems/e0d1e002-0e13-5965-8806-d5de291a3184
-- title:
--   Hd: measure Preserving comp equiv
-- statement:
--   The Hd construction uses the measure Preserving comp equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinHalfPlane/SchwartzBruhatMajorants/MeasurePreservingCompEquiv.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinHalfPlane/SchwartzBruhatMajorants/MeasurePreservingCompEquiv.lean#L13-L27

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Mathlib
import Definitions.hex_b4.hex_e5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_MeasurePreservingCompEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LtrFourier GlobalTheory.CompanionTheory.LtrFourier.Hd
open MeasureTheory

theorem GlobalTheory.CompanionTheory.LtrFourier.Hd.measurePreserving_comp_equiv {ι κ : Type} [Fintype ι] [Fintype κ] {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] (e : κ ≃ ι) :
    MeasurePreserving (fun x : ι → α ↦ x ∘ e) (Measure.pi fun _ ↦ μ)
      (Measure.pi fun _ ↦ μ) := by sorry
