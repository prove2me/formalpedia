-- Prove2me | Theorems.hex_f5.hex_de.Thm_BookProof_QuadFockEsa_hermCol_apply
-- name    : BookProof.QuadFockEsa.hermCol_apply
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T21:07:47.12459+00:00
-- url     : https://prove2.me/theorems/f5de026c-91b1-453b-9d2c-1a0d42d12e53
-- title:
--   `BookProof.QuadFockEsa.hermCol_apply` (e : ℕ ≃ (Fin d →₀ ℕ)) (T : Module.End ℂ (MvPolynomial (Fin d) ℂ)) (k j : ℕ) : hermCol e T k j = (inner ℂ (hermiteMvLp (e j)) (pgLp (T (hpsi (
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQuadraticFockEsa`.
--
--   `BookProof.QuadFockEsa.hermCol_apply` (e : ℕ ≃ (Fin d →₀ ℕ)) (T : Module.End ℂ (MvPolynomial (Fin d) ℂ)) (k j : ℕ) : hermCol e T k j = (inner ℂ (hermiteMvLp (e j)) (pgLp (T (hpsi (e k)))) : ℂ)
--
--   Formalization note: Lean 4 identifier `BookProof.QuadFockEsa.hermCol_apply`.

-- Generated from ChapterQuadraticFockEsa.lean — theorem BookProof.QuadFockEsa.hermCol_apply
import Definitions.hex_a5.hex_9c.Def_ChapterGradedBandSchurEsa
import Definitions.hex_cd.hex_93.Def_ChapterGradedBandSchurEsaPromoted
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Mathlib
import Definitions.hex_86.hex_71.Def_ChapterQuadraticFockEsa
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
import Definitions.hex_86.hex_71.Def_ChapterQuadraticFockEsa
open BookProof.FockSecondQuantization
open BookProof.HermiteBand
open BookProof.HermiteGalerkin
open BookProof.HermiteProductBasis
open BookProof.HermiteProductCore
open BookProof.QuadFockEsa



open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.GradedBandSchur
open BookProof.FockSecondQuantization BookProof.NavierStokesFlow
open BookProof.HermiteGalerkin BookProof.FarisLavine
open BookProof.YangMillsHermite BookProof.FullQuadratic
open BookProof.NavierStokesFlow.DifferentialL2

noncomputable section

variable {d : ℕ}

theorem BookProof.QuadFockEsa.hermCol_apply (e : ℕ ≃ (Fin d →₀ ℕ)) (T : Module.End ℂ (MvPolynomial (Fin d) ℂ))
    (k j : ℕ) :
    hermCol e T k j = (inner ℂ (hermiteMvLp (e j)) (pgLp (T (hpsi (e k)))) : ℂ) := by sorry
