-- Prove2me | Theorems.hex_fb.hex_19.Thm_BookProof_HermiteStrichartzQG_qg3D_not_bounded
-- name    : BookProof.HermiteStrichartzQG.qg3D_not_bounded
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T16:01:50.852959+00:00
-- url     : https://prove2.me/theorems/fb19cbf6-d631-48a6-b744-c2d97c3d960d
-- title:
--   `BookProof.HermiteStrichartzQG.qg3D_not_bounded` : ¬ ∃ C : ℝ, ∀ f : hermiteCore, ‖qg3DHermiteHamiltonian (fun k _ => (k : ℝ)) 0 0 f‖ ≤ C * ‖(f : L2R)‖
-- statement:
--   Prove the following Lean 4 theorem from `ChapterStrichartzHermiteQG`.
--
--   `BookProof.HermiteStrichartzQG.qg3D_not_bounded` : ¬ ∃ C : ℝ, ∀ f : hermiteCore, ‖qg3DHermiteHamiltonian (fun k _ => (k : ℝ)) 0 0 f‖ ≤ C * ‖(f : L2R)‖
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteStrichartzQG.qg3D_not_bounded`.

-- Generated from ChapterStrichartzHermiteQG.lean — theorem BookProof.HermiteStrichartzQG.qg3D_not_bounded
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_4b.hex_42.Def_ChapterStrichartzHermiteQG
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
open BookProof.QuantumGravityDensitized
open BookProof.HermiteStrichartzQG



open MeasureTheory BookProof.HermiteCore BookProof.FarisLavine
open BookProof.QuantumGravityDensitized

theorem BookProof.HermiteStrichartzQG.qg3D_not_bounded :
    ¬ ∃ C : ℝ, ∀ f : hermiteCore,
      ‖qg3DHermiteHamiltonian (fun k _ => (k : ℝ)) 0 0 f‖ ≤ C * ‖(f : L2R)‖ := by sorry
