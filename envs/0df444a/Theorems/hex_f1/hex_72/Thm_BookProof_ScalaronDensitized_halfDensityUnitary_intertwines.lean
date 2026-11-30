-- Prove2me | Theorems.hex_f1.hex_72.Thm_BookProof_ScalaronDensitized_halfDensityUnitary_intertwines
-- name    : BookProof.ScalaronDensitized.halfDensityUnitary_intertwines
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T19:47:54.377365+00:00
-- url     : https://prove2.me/theorems/f172051d-967f-452c-8478-81f45ee3e0f7
-- title:
--   `BookProof.ScalaronDensitized.halfDensityUnitary_intertwines` (x : physConfCore M alpha) : ((densConfOp M alpha ⟨halfDensityUnitary (x : Lp ℂ 2 physMeasure), halfDensityUnitary_mem
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalaronDensitizedTransfer`.
--
--   `BookProof.ScalaronDensitized.halfDensityUnitary_intertwines` (x : physConfCore M alpha) : ((densConfOp M alpha ⟨halfDensityUnitary (x : Lp ℂ 2 physMeasure), halfDensityUnitary_mem_densConfCore M alpha x⟩ : densConfCore M alpha) : Lp ℂ 2 qgSrcMeasure) = halfDensityUnitary ((physConfOp M alpha x : physConfCore M alpha) : Lp ℂ 2 physMeasure)
--
--   Formalization note: Lean 4 identifier `BookProof.ScalaronDensitized.halfDensityUnitary_intertwines`.

-- Generated from ChapterScalaronDensitizedTransfer.lean — theorem BookProof.ScalaronDensitized.halfDensityUnitary_intertwines
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Mathlib
import Definitions.hex_7a.hex_00.Def_ChapterScalaronDensitizedTransfer
import Definitions.hex_8c.hex_4d.Def_ChapterLinftyMultiplication
import Definitions.hex_89.hex_2a.Def_ChapterNavierStokesFockContinuum
import Definitions.hex_75.hex_7a.Def_ChapterQuantumGravityHalfDensity
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Theorems.hex_9a.hex_ba.Thm_BookProof_ScalaronDensitized_halfDensityUnitary_mem_densConfCore
open BookProof.ChapterLinftyMultiplication
open BookProof.NavierStokesFlow.FockContinuum
open BookProof.QuantumGravityHalfDensity
open BookProof.Starobinsky
open BookProof.ScalaronDensitized



open MeasureTheory Set Filter Topology
open BookProof.Starobinsky BookProof.QuantumGravityDensitized
open BookProof.QuantumGravityHalfDensity
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.FockContinuum
open BookProof.FarisLavine BookProof.StoneBridge
open BookProof.ChapterStoneResolvent BookProof.EsaClosure

noncomputable section

variable (M alpha : ℝ)

theorem BookProof.ScalaronDensitized.halfDensityUnitary_intertwines (x : physConfCore M alpha) :
    ((densConfOp M alpha ⟨halfDensityUnitary (x : Lp ℂ 2 physMeasure),
        halfDensityUnitary_mem_densConfCore M alpha x⟩ : densConfCore M alpha) :
          Lp ℂ 2 qgSrcMeasure)
      = halfDensityUnitary ((physConfOp M alpha x : physConfCore M alpha) :
          Lp ℂ 2 physMeasure) := by sorry
