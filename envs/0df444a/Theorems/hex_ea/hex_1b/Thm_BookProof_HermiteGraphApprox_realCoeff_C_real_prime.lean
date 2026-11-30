-- Prove2me | Theorems.hex_ea.hex_1b.Thm_BookProof_HermiteGraphApprox_realCoeff_C_real_prime
-- name    : BookProof.HermiteGraphApprox.realCoeff_C_real_prime
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T20:42:27.996748+00:00
-- url     : https://prove2.me/theorems/ea1b99c0-d585-4f7a-bd4e-bff3fbabda1e
-- title:
--   BookProof.HermiteGraphApprox.realCoeff_C_real'
-- statement:
--   BookProof.HermiteGraphApprox.realCoeff_C_real'

-- Generated from ChapterHermiteGraphApprox.lean — theorem BookProof.HermiteGraphApprox.realCoeff_C_real'
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_ee.hex_5f.Def_ChapterQgOneParticleCcEsa
import Definitions.hex_7a.hex_62.Def_ChapterDegSchrodingerCore
import Definitions.hex_21.hex_7e.Def_ChapterDegKatoEsa
import Definitions.hex_89.hex_eb.Def_ChapterDegEnergyEstimate
import Definitions.hex_c5.hex_97.Def_ChapterHermiteLadderOrder
import Definitions.hex_14.hex_e3.Def_ChapterConvolutionCalc
import Mathlib
import Definitions.hex_41.hex_a8.Def_ChapterHermiteGraphApprox
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_5a.hex_fc.Def_ChapterFockWeightedSchurEsa
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_14.hex_6e.Def_ChapterHermiteLadderShift
open BookProof.YangMillsHermite



open MeasureTheory SchwartzMap MvPolynomial Filter Topology
open BookProof.FarisLavine BookProof.StrichartzWave BookProof.ScalaronEsa
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.QgOneParticleCc BookProof.YangMillsHermite
open BookProof.DegSchrodinger BookProof.DegKatoEsa BookProof.DegEnergy BookProof.HermiteLadder
open BookProof.ConvolutionCalc
open scoped ENNReal

noncomputable section

variable {d : ℕ}

theorem BookProof.HermiteGraphApprox.realCoeff_C_real_prime (c : ℝ) : RealCoeff (C ((c : ℝ) : ℂ) : MvPolynomial (Fin d) ℂ) := by sorry
