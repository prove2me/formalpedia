-- Prove2me | Theorems.hex_f8.hex_22.Thm_BookProof_DegEnergy_integrable_of_cc
-- name    : BookProof.DegEnergy.integrable_of_cc
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T09:29:29.911729+00:00
-- url     : https://prove2.me/theorems/f822d6c0-06e7-4e7d-98b7-4f5e9e32f201
-- title:
--   `BookProof.DegEnergy.integrable_of_cc` {f : Vd d → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) : Integrable f (volume : Measure (Vd d))
-- statement:
--   Prove the following Lean 4 theorem from `ChapterDegEnergyEstimate`.
--
--   `BookProof.DegEnergy.integrable_of_cc` {f : Vd d → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) : Integrable f (volume : Measure (Vd d))
--
--   Formalization note: Lean 4 identifier `BookProof.DegEnergy.integrable_of_cc`.

-- Generated from ChapterDegEnergyEstimate.lean — theorem BookProof.DegEnergy.integrable_of_cc
import Definitions.hex_ee.hex_5f.Def_ChapterQgOneParticleCcEsa
import Definitions.hex_7a.hex_62.Def_ChapterDegSchrodingerCore
import Definitions.hex_14.hex_e3.Def_ChapterConvolutionCalc
import Mathlib
import Definitions.hex_89.hex_eb.Def_ChapterDegEnergyEstimate
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_5a.hex_fc.Def_ChapterFockWeightedSchurEsa
open BookProof.HermiteProductCore
open BookProof.DegEnergy



open MeasureTheory
open BookProof.HermiteProductCore BookProof.QgOneParticleCc BookProof.DegSchrodinger
open BookProof.ConvolutionCalc

noncomputable section

variable {d : ℕ}

theorem BookProof.DegEnergy.integrable_of_cc {f : Vd d → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable f (volume : Measure (Vd d)) := by sorry
