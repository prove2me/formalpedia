-- Prove2me | Theorems.hex_fd.hex_ee.Thm_BookProof_QgTruncationResolvent_esa_core_of_ext
-- name    : BookProof.QgTruncationResolvent.esa_core_of_ext
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:36:30.463849+00:00
-- url     : https://prove2.me/theorems/fdeeb1be-a47e-4a10-8f48-2fc18d3bdbf0
-- title:
--   `BookProof.QgTruncationResolvent.esa_core_of_ext` (d : CoreData F) (hesa : EssentiallySelfAdjointOn d.C.dom d.ext) : EssentiallySelfAdjointOn d.C₀ d.H₀
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgTruncationResolvent`.
--
--   `BookProof.QgTruncationResolvent.esa_core_of_ext` (d : CoreData F) (hesa : EssentiallySelfAdjointOn d.C.dom d.ext) : EssentiallySelfAdjointOn d.C₀ d.H₀
--
--   Formalization note: Lean 4 identifier `BookProof.QgTruncationResolvent.esa_core_of_ext`.

-- Generated from ChapterQgTruncationResolvent.lean — theorem BookProof.QgTruncationResolvent.esa_core_of_ext
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Mathlib
import Definitions.hex_e2.hex_f9.Def_ChapterQgTruncationResolvent
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_16.hex_45.Def_ChapterLeafGaps
import Definitions.hex_78.hex_d5.Def_ChapterQgTimeIndependentFlow
open BookProof.QgOuterFockCoreFL
open BookProof.QgOuterFockCoreFL
open BookProof.QgTruncationResolvent



open Filter Topology
open BookProof.FarisLavine BookProof.EsaClosure BookProof.StoneBridge
open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato
open BookProof.QgOuterFockCoreFL BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.ScalaronEsa BookProof.DirectSumEsa

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem BookProof.QgTruncationResolvent.esa_core_of_ext (d : CoreData F) (hesa : EssentiallySelfAdjointOn d.C.dom d.ext) :
    EssentiallySelfAdjointOn d.C₀ d.H₀ := by sorry
