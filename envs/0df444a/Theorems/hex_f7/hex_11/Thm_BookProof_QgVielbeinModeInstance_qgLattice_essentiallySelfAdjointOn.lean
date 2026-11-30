-- Prove2me | Theorems.hex_f7.hex_11.Thm_BookProof_QgVielbeinModeInstance_qgLattice_essentiallySelfAdjointOn
-- name    : BookProof.QgVielbeinModeInstance.qgLattice_essentiallySelfAdjointOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:37:49.351607+00:00
-- url     : https://prove2.me/theorems/f7113f44-af52-4fc6-943f-4a03d5c9db0c
-- title:
--   `BookProof.QgVielbeinModeInstance.qgLattice_essentiallySelfAdjointOn` (W : WallPot) (sig : VMode L → ℝ) (hsig : ∀ a, 1 ≤ sig a) (g : ℝ) : EssentiallySelfAdjointOn (secN W (qgLattic
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgVielbeinModeInstance`.
--
--   `BookProof.QgVielbeinModeInstance.qgLattice_essentiallySelfAdjointOn` (W : WallPot) (sig : VMode L → ℝ) (hsig : ∀ a, 1 ≤ sig a) (g : ℝ) : EssentiallySelfAdjointOn (secN W (qgLatticeModes L sig hsig g)).dom (secData W (qgLatticeModes L sig hsig g)).ext
--
--   Formalization note: Lean 4 identifier `BookProof.QgVielbeinModeInstance.qgLattice_essentiallySelfAdjointOn`.

-- Generated from ChapterQgVielbeinModeInstance.lean — theorem BookProof.QgVielbeinModeInstance.qgLattice_essentiallySelfAdjointOn
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_c2.hex_4e.Def_ChapterQgVielbeinModeInstance
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_1f.hex_83.Def_ChapterQgOuterFockFlow
open BookProof.QgOuterFockCoreFL
open BookProof.QgOuterFockCoreFL.CoreData
open BookProof.QgVielbeinModeInstance



open BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.FarisLavine BookProof.QgOuterFockCoreFL

noncomputable section

variable {ι : Type*}

variable [Fintype ι] [DecidableEq ι]
variable (L : ℕ) [NeZero L]

theorem BookProof.QgVielbeinModeInstance.qgLattice_essentiallySelfAdjointOn (W : WallPot) (sig : VMode L → ℝ)
    (hsig : ∀ a, 1 ≤ sig a) (g : ℝ) :
    EssentiallySelfAdjointOn (secN W (qgLatticeModes L sig hsig g)).dom
      (secData W (qgLatticeModes L sig hsig g)).ext := by sorry
