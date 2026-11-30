-- Prove2me | Theorems.hex_e9.hex_5e.Thm_BookProof_VielbeinFock_vielbeinFock_esa
-- name    : BookProof.VielbeinFock.vielbeinFock_esa
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T16:51:06.15364+00:00
-- url     : https://prove2.me/theorems/e95ec1d7-bb85-40f5-9246-0b8e82c4ad64
-- title:
--   `BookProof.VielbeinFock.vielbeinFock_esa` (M alpha : ℝ) (d : ℕ) (om : Fin d → ℝ) : EssentiallySelfAdjointOn (vielbeinFockCore d) (vielbeinFockHamiltonian M alpha d om)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterVielbeinFiberFock`.
--
--   `BookProof.VielbeinFock.vielbeinFock_esa` (M alpha : ℝ) (d : ℕ) (om : Fin d → ℝ) : EssentiallySelfAdjointOn (vielbeinFockCore d) (vielbeinFockHamiltonian M alpha d om)
--
--   Formalization note: Lean 4 identifier `BookProof.VielbeinFock.vielbeinFock_esa`.

-- Generated from ChapterVielbeinFiberFock.lean — theorem BookProof.VielbeinFock.vielbeinFock_esa
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_1f.hex_4c.Def_ChapterScalaronFockEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_2e.hex_f8.Def_ChapterVielbeinFiberFock
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
open BookProof.VielbeinFock


open Filter Topology MeasureTheory


open BookProof.Starobinsky BookProof.ScalaronEsa BookProof.ScalaronFock
open BookProof.DirectSumEsa BookProof.StoneBridge BookProof.EsaClosure
open BookProof.FarisLavine BookProof.ChapterStoneResolvent

noncomputable section

theorem BookProof.VielbeinFock.vielbeinFock_esa (M alpha : ℝ) (d : ℕ) (om : Fin d → ℝ) :
    EssentiallySelfAdjointOn (vielbeinFockCore d) (vielbeinFockHamiltonian M alpha d om) := by sorry
