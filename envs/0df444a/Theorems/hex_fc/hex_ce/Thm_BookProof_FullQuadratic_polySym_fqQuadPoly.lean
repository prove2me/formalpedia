-- Prove2me | Theorems.hex_fc.hex_ce.Thm_BookProof_FullQuadratic_polySym_fqQuadPoly
-- name    : BookProof.FullQuadratic.polySym_fqQuadPoly
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T12:28:52.519196+00:00
-- url     : https://prove2.me/theorems/fcce1e70-0df8-4f00-9892-b9f05e854bde
-- title:
--   `BookProof.FullQuadratic.polySym_fqQuadPoly` (P Q S : Fin d → Fin d → ℝ) : BookProof.YangMillsHermite.PolySym (fqQuadPoly P Q S)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFullQuadraticEsa`.
--
--   `BookProof.FullQuadratic.polySym_fqQuadPoly` (P Q S : Fin d → Fin d → ℝ) : BookProof.YangMillsHermite.PolySym (fqQuadPoly P Q S)
--
--   Formalization note: Lean 4 identifier `BookProof.FullQuadratic.polySym_fqQuadPoly`.

-- Generated from ChapterFullQuadraticEsa.lean — theorem BookProof.FullQuadratic.polySym_fqQuadPoly
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_a1.hex_4f.Def_ChapterQuadratureEsa
import Definitions.hex_d9.hex_61.Def_ChapterCarlemanTwoStepPromoted
import Definitions.hex_4e.hex_94.Def_ChapterCarlemanSimplexPromoted
import Definitions.hex_dd.hex_b4.Def_ChapterModeQuadraticEsaPromoted
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_9d.hex_97.Def_ChapterSirkFinitePrecision
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_9d.hex_97.Def_ChapterSirkFinitePrecision
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.SirkFinitePrecision
open BookProof.SirkFinitePrecision.CertInterval
open BookProof.YangMillsHermite
open BookProof.FullQuadratic



open Finset MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.FarisLavine
open BookProof.HyperbolicQuadratic
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.QuadratureEsa
open BookProof.CarlemanTwoStep
open BookProof.CarlemanSimplex
open BookProof.ModeQuadratic
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

theorem BookProof.FullQuadratic.polySym_fqQuadPoly (P Q S : Fin d → Fin d → ℝ) :
    BookProof.YangMillsHermite.PolySym (fqQuadPoly P Q S) := by sorry
