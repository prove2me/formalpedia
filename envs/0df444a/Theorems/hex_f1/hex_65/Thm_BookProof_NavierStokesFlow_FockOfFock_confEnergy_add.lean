-- Prove2me | Theorems.hex_f1.hex_65.Thm_BookProof_NavierStokesFlow_FockOfFock_confEnergy_add
-- name    : BookProof.NavierStokesFlow.FockOfFock.confEnergy_add
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T06:42:16.877777+00:00
-- url     : https://prove2.me/theorems/f165eb50-8c8b-41e2-b8e9-51d67320e1de
-- title:
--   `BookProof.NavierStokesFlow.FockOfFock.confEnergy_add` (ω₁ ω₂ : M → ℝ) (n : Conf M) : confEnergy (ω₁ + ω₂) n = confEnergy ω₁ n + confEnergy ω₂ n
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesFockEsa`.
--
--   `BookProof.NavierStokesFlow.FockOfFock.confEnergy_add` (ω₁ ω₂ : M → ℝ) (n : Conf M) : confEnergy (ω₁ + ω₂) n = confEnergy ω₁ n + confEnergy ω₂ n
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.FockOfFock.confEnergy_add`.

-- Generated from ChapterNavierStokesFockEsa.lean — theorem BookProof.NavierStokesFlow.FockOfFock.confEnergy_add
import Mathlib
import Definitions.hex_b9.hex_03.Def_ChapterNavierStokesFockEsa
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
open BookProof.FockOneParticleGap
open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.FockOfFock


open MeasureTheory



open FullEsa LagrangianEsa

variable {M : Type*} [DecidableEq M]

theorem BookProof.NavierStokesFlow.FockOfFock.confEnergy_add (ω₁ ω₂ : M → ℝ) (n : Conf M) :
    confEnergy (ω₁ + ω₂) n = confEnergy ω₁ n + confEnergy ω₂ n := by sorry
