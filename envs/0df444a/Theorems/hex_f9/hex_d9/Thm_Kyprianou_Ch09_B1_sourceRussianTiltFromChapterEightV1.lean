-- Prove2me | Theorems.hex_f9.hex_d9.Thm_Kyprianou_Ch09_B1_sourceRussianTiltFromChapterEightV1
-- name    : Kyprianou.Ch09.B1.sourceRussianTiltFromChapterEightV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:28:46.276842+00:00
-- url     : https://prove2.me/theorems/f9d9dc4a-d78d-55f4-a459-5a9a51552376
-- title:
--   The Chapter 9 scale inherits the Chapter 8 exponential tilt
-- statement:
--   On the original spectrally negative process the Chapter 9 scale and its exponential damping at the Chapter 8 right root are nondecreasing; that root is above one when ψ(1)<q.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_3e.hex_de.Thm_Kyprianou_Ch08_StageB_source_result8_2_v2_actual_height_law
import Theorems.hex_a2.hex_c5.Thm_Kyprianou_Ch08_StageB_source_result8_2_v2_scale_representation
import Theorems.hex_e4.hex_7f.Thm_Kyprianou_Ch08_StageB_tiltedScale_monotone_of_excursionRepresentationV1
import Theorems.hex_d7.hex_cb.Thm_Kyprianou_Ch09_sourceScaleEqChapterEightV1
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- The exact Chapter 9 scale at positive q has nondecreasing damping
at the Chapter 8 right root. The root exceeds one if ψ(1)<q. -/

theorem Kyprianou.Ch09.B1.sourceRussianTiltFromChapterEightV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (q : ℝ) (W : ℝ → ℝ) (V : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : Kyprianou.Ch09.B1.IsScale ψ q W)
    (hV : HasSourceScaleFamily ψ V)
    (hDom : IsScaleTransformDomainBridge ψ q)
    (hq : ψ 1 < q) :
    let φ := Phi ψ q
    1 < φ ∧ MonotoneOn W (Ici 0) ∧
      MonotoneOn (fun y => Real.exp (-φ * y) * W y) (Ici 0) := by sorry
