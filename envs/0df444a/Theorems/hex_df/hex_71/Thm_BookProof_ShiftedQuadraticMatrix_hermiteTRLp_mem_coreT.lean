-- Prove2me | Theorems.hex_df.hex_71.Thm_BookProof_ShiftedQuadraticMatrix_hermiteTRLp_mem_coreT
-- name    : BookProof.ShiftedQuadraticMatrix.hermiteTRLp_mem_coreT
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T12:45:43.477172+00:00
-- url     : https://prove2.me/theorems/df71165d-0a38-4519-b7b3-bb92d6880537
-- title:
--   `BookProof.ShiftedQuadraticMatrix.hermiteTRLp_mem_coreT` (O : Matrix (Fin d) (Fin d) ℝ) (a k : Vd d) (α : Fin d →₀ ℕ) : hermiteTRLp O a k α ∈ polyGaussCoreT a k
-- statement:
--   Prove the following Lean 4 theorem from `ChapterShiftedQuadraticMatrixEsa`.
--
--   `BookProof.ShiftedQuadraticMatrix.hermiteTRLp_mem_coreT` (O : Matrix (Fin d) (Fin d) ℝ) (a k : Vd d) (α : Fin d →₀ ℕ) : hermiteTRLp O a k α ∈ polyGaussCoreT a k
--
--   Formalization note: Lean 4 identifier `BookProof.ShiftedQuadraticMatrix.hermiteTRLp_mem_coreT`.

-- Generated from ChapterShiftedQuadraticMatrixEsa.lean — theorem BookProof.ShiftedQuadraticMatrix.hermiteTRLp_mem_coreT
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_a8.hex_0b.Def_ChapterQuadraticRotationEsa
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_23.hex_db.Def_ChapterShiftedQuadraticMatrixEsa
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_c6.hex_c6.Def_ChapterShiftedHermiteCore
open BookProof.HermiteProductBasis
open BookProof.HermiteProductCore
open BookProof.ShiftedHermiteCore
open BookProof.ShiftedQuadraticMatrix



open MeasureTheory MvPolynomial Matrix
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HyperbolicQuadratic
open BookProof.QuadraticRotation
open BookProof.ShiftedHermiteCore
open BookProof.ShiftedQuadratic
open BookProof.FarisLavine
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

theorem BookProof.ShiftedQuadraticMatrix.hermiteTRLp_mem_coreT (O : Matrix (Fin d) (Fin d) ℝ) (a k : Vd d) (α : Fin d →₀ ℕ) :
    hermiteTRLp O a k α ∈ polyGaussCoreT a k := by sorry
