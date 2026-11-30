-- Prove2me | Theorems.hex_f6.hex_b0.Thm_BookProof_HermiteStrichartzQG_hermiteCoreOp_deficiencyTrivialAt
-- name    : BookProof.HermiteStrichartzQG.hermiteCoreOp_deficiencyTrivialAt
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T23:17:58.739472+00:00
-- url     : https://prove2.me/theorems/f6b09b68-addb-469f-8490-9df296cdce04
-- title:
--   `BookProof.HermiteStrichartzQG.hermiteCoreOp_deficiencyTrivialAt` (lam : ℕ → ℝ) {z : ℂ} (hz : z.im ≠ 0) : DeficiencyTrivialAt hermiteCore (hermiteCoreOp lam) z
-- statement:
--   Prove the following Lean 4 theorem from `ChapterStrichartzHermiteQG`.
--
--   `BookProof.HermiteStrichartzQG.hermiteCoreOp_deficiencyTrivialAt` (lam : ℕ → ℝ) {z : ℂ} (hz : z.im ≠ 0) : DeficiencyTrivialAt hermiteCore (hermiteCoreOp lam) z
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteStrichartzQG.hermiteCoreOp_deficiencyTrivialAt`.

-- Generated from ChapterStrichartzHermiteQG.lean — theorem BookProof.HermiteStrichartzQG.hermiteCoreOp_deficiencyTrivialAt
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Mathlib
import Definitions.hex_4b.hex_42.Def_ChapterStrichartzHermiteQG
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
open BookProof.HermiteCore
open BookProof.HermiteStrichartzQG



open MeasureTheory BookProof.HermiteCore BookProof.FarisLavine
open BookProof.QuantumGravityDensitized

theorem BookProof.HermiteStrichartzQG.hermiteCoreOp_deficiencyTrivialAt (lam : ℕ → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    DeficiencyTrivialAt hermiteCore (hermiteCoreOp lam) z := by sorry
