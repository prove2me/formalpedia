-- Prove2me | Theorems.hex_f7.hex_92.Thm_BookProof_QuadFockEsa_pgLp_hcomb
-- name    : BookProof.QuadFockEsa.pgLp_hcomb
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T21:29:56.380767+00:00
-- url     : https://prove2.me/theorems/f79282bf-aca4-4c7d-bbab-1517a92256db
-- title:
--   `BookProof.QuadFockEsa.pgLp_hcomb` (f : (Fin d →₀ ℕ) →₀ ℂ) : pgLp (hcomb f) = ∑ γ ∈ f.support, f γ • hermiteMvLp γ
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQuadraticFockEsa`.
--
--   `BookProof.QuadFockEsa.pgLp_hcomb` (f : (Fin d →₀ ℕ) →₀ ℂ) : pgLp (hcomb f) = ∑ γ ∈ f.support, f γ • hermiteMvLp γ
--
--   Formalization note: Lean 4 identifier `BookProof.QuadFockEsa.pgLp_hcomb`.

-- Generated from ChapterQuadraticFockEsa.lean — theorem BookProof.QuadFockEsa.pgLp_hcomb
import Definitions.hex_a5.hex_9c.Def_ChapterGradedBandSchurEsa
import Definitions.hex_cd.hex_93.Def_ChapterGradedBandSchurEsaPromoted
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Mathlib
import Definitions.hex_86.hex_71.Def_ChapterQuadraticFockEsa
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
import Definitions.hex_86.hex_71.Def_ChapterQuadraticFockEsa
open BookProof.HermiteBand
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

theorem BookProof.QuadFockEsa.pgLp_hcomb (f : (Fin d →₀ ℕ) →₀ ℂ) :
    pgLp (hcomb f) = ∑ γ ∈ f.support, f γ • hermiteMvLp γ := by sorry
