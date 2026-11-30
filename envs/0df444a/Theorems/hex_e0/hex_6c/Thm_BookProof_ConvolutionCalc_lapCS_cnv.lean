-- Prove2me | Theorems.hex_e0.hex_6c.Thm_BookProof_ConvolutionCalc_lapCS_cnv
-- name    : BookProof.ConvolutionCalc.lapCS_cnv
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T09:12:49.336597+00:00
-- url     : https://prove2.me/theorems/e06c4e63-3d4b-47d6-8fb7-b877d2272951
-- title:
--   `BookProof.ConvolutionCalc.lapCS_cnv` {u ρ : Vd d → ℂ} (hu : LocallyIntegrable u (volume : Measure (Vd d))) (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hc : HasCompactSupport ρ) (
-- statement:
--   Prove the following Lean 4 theorem from `ChapterConvolutionCalc`.
--
--   `BookProof.ConvolutionCalc.lapCS_cnv` {u ρ : Vd d → ℂ} (hu : LocallyIntegrable u (volume : Measure (Vd d))) (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hc : HasCompactSupport ρ) (S : Finset (Fin d)) (x : Vd d) : lapCS S (cnv u ρ) x = cnv u (lapCS S ρ) x
--
--   Formalization note: Lean 4 identifier `BookProof.ConvolutionCalc.lapCS_cnv`.

-- Generated from ChapterConvolutionCalc.lean — theorem BookProof.ConvolutionCalc.lapCS_cnv
import Definitions.hex_ee.hex_5f.Def_ChapterQgOneParticleCcEsa
import Definitions.hex_7a.hex_62.Def_ChapterDegSchrodingerCore
import Mathlib
import Definitions.hex_14.hex_e3.Def_ChapterConvolutionCalc
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.HermiteProductCore
open BookProof.ConvolutionCalc



open MeasureTheory
open BookProof.HermiteProductCore BookProof.QgOneParticleCc BookProof.DegSchrodinger

noncomputable section

variable {d : ℕ}

theorem BookProof.ConvolutionCalc.lapCS_cnv {u ρ : Vd d → ℂ} (hu : LocallyIntegrable u (volume : Measure (Vd d)))
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (S : Finset (Fin d)) (x : Vd d) :
    lapCS S (cnv u ρ) x = cnv u (lapCS S ρ) x := by sorry
