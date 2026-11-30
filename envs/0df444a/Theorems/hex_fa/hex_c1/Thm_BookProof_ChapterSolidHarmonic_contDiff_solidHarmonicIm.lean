-- Prove2me | Theorems.hex_fa.hex_c1.Thm_BookProof_ChapterSolidHarmonic_contDiff_solidHarmonicIm
-- name    : BookProof.ChapterSolidHarmonic.contDiff_solidHarmonicIm
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T14:54:24.464973+00:00
-- url     : https://prove2.me/theorems/fac1d181-f198-4532-a510-8fe96f8b050e
-- title:
--   `BookProof.ChapterSolidHarmonic.contDiff_solidHarmonicIm` (u v e : E) (l μ : ℕ) : ContDiff ℝ 2 (solidHarmonicIm u v e l μ)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSolidHarmonic`.
--
--   `BookProof.ChapterSolidHarmonic.contDiff_solidHarmonicIm` (u v e : E) (l μ : ℕ) : ContDiff ℝ 2 (solidHarmonicIm u v e l μ)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterSolidHarmonic.contDiff_solidHarmonicIm`.

-- Generated from ChapterSolidHarmonic.lean — theorem BookProof.ChapterSolidHarmonic.contDiff_solidHarmonicIm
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

theorem BookProof.ChapterSolidHarmonic.contDiff_solidHarmonicIm (u v e : E) (l μ : ℕ) :
    ContDiff ℝ 2 (solidHarmonicIm u v e l μ) := by sorry
