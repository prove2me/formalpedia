-- Prove2me | Theorems.hex_f9.hex_c4.Thm_BookProof_ChapterSolidHarmonic_fderiv_angular
-- name    : BookProof.ChapterSolidHarmonic.fderiv_angular
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T14:39:06.617112+00:00
-- url     : https://prove2.me/theorems/f9c43937-c12a-4b44-8bae-15f425b260ce
-- title:
--   `BookProof.ChapterSolidHarmonic.fderiv_angular` (u v : E) (μ : ℕ) (x w : E) : fderiv ℝ (angular u v μ) x w = ((μ : ℂ) * (nullCLM u v x) ^ (μ - 1) * nullCLM u v w).re
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSolidHarmonic`.
--
--   `BookProof.ChapterSolidHarmonic.fderiv_angular` (u v : E) (μ : ℕ) (x w : E) : fderiv ℝ (angular u v μ) x w = ((μ : ℂ) * (nullCLM u v x) ^ (μ - 1) * nullCLM u v w).re
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterSolidHarmonic.fderiv_angular`.

-- Generated from ChapterSolidHarmonic.lean — theorem BookProof.ChapterSolidHarmonic.fderiv_angular
import Definitions.hex_ac.hex_20.Def_ChapterRadialLaplacian
import Definitions.hex_25.hex_b8.Def_ChapterLaplacianProduct
import Definitions.hex_99.hex_1d.Def_ChapterSolidHarmonicTools
import Definitions.hex_43.hex_db.Def_ChapterLegendrePolynomial
import Mathlib
import Definitions.hex_71.hex_b7.Def_ChapterSolidHarmonic
open BookProof.ChapterSolidHarmonic



open Laplacian InnerProductSpace Polynomial
open BookProof.ChapterRadialLaplacian BookProof.ChapterLaplacianProduct
open BookProof.ChapterSolidHarmonicTools BookProof.ChapterLegendrePolynomial
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem BookProof.ChapterSolidHarmonic.fderiv_angular (u v : E) (μ : ℕ) (x w : E) :
    fderiv ℝ (angular u v μ) x w = ((μ : ℂ) * (nullCLM u v x) ^ (μ - 1) * nullCLM u v w).re := by sorry
