-- Prove2me | Theorems.hex_f4.hex_d2.Thm_BookProof_NavierStokesFlow_DifferentialL2_intertwined_canH
-- name    : BookProof.NavierStokesFlow.DifferentialL2.intertwined_canH
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-02T23:45:34.513692+00:00
-- url     : https://prove2.me/theorems/f4d26333-9655-49e2-9922-3fdf74acf012
-- title:
--   The Lean 4 theorem `intertwined_canH` in the `ChapterNavierStokesDifferentialL2` chapter of the timepiece formalization
-- statement:
--   The Lean 4 theorem `intertwined_canH` in the `ChapterNavierStokesDifferentialL2` chapter of the timepiece formalization.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterNavierStokesDifferentialL2.lean

-- Generated from ChapterNavierStokesDifferentialL2.lean — theorem BookProof.NavierStokesFlow.DifferentialL2.intertwined_canH
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_0b.hex_ab.Def_ChapterNavierStokesLagrangianEsa
import Mathlib
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_2c.hex_26.Def_ChapterNavierStokesCanonicalVector
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_43.hex_2b.Def_ChapterNavierStokesThreeComponent
import Definitions.hex_9d.hex_97.Def_ChapterSirkFinitePrecision
open BookProof.HermiteProductCore
open BookProof.NavierStokesFlow.CanonicalVector
open BookProof.NavierStokesFlow.ThreeComponent
open BookProof.SirkFinitePrecision
open BookProof.SirkFinitePrecision.CertInterval
open BookProof.NavierStokesFlow.DifferentialL2

variable {d : ℕ}
variable (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ)



open MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.LpNat BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine
open BookProof.NavierStokesFlow.ThreeComponent BookProof.NavierStokesFlow.CanonicalVector
open BookProof.NavierStokesFlow.LagrangianEsa

noncomputable section

set_option maxHeartbeats 4000000 in
-- The transport arguments unfold operators on a submodule of `L²(ℝ³)` through several
-- linear equivalences, so the default heartbeat budget is not enough.

theorem BookProof.NavierStokesFlow.DifferentialL2.intertwined_canH :
    Intertwined (canH A c) (nsDiffH A (fun j => Real.sqrt 2 * c j)) := by sorry
