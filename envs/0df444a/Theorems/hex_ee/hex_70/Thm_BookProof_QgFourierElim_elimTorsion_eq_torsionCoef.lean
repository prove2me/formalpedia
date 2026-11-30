-- Prove2me | Theorems.hex_ee.hex_70.Thm_BookProof_QgFourierElim_elimTorsion_eq_torsionCoef
-- name    : BookProof.QgFourierElim.elimTorsion_eq_torsionCoef
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-01T21:27:48.291013+00:00
-- url     : https://prove2.me/theorems/ee70dcb2-ea49-493a-aaea-1a669372abe9
-- title:
--   `BookProof.QgFourierElim.elimTorsion_eq_torsionCoef` (k : Mom) (mu nu i : Fin 3) (z : CMode) : elimTorsion k mu nu i z = if z.1 = k then torsionCoef k mu nu i z else 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgFourierElimination`.
--
--   `BookProof.QgFourierElim.elimTorsion_eq_torsionCoef` (k : Mom) (mu nu i : Fin 3) (z : CMode) : elimTorsion k mu nu i z = if z.1 = k then torsionCoef k mu nu i z else 0
--
--   Formalization note: Lean 4 identifier `BookProof.QgFourierElim.elimTorsion_eq_torsionCoef`.

-- Generated from ChapterQgFourierElimination.lean — theorem BookProof.QgFourierElim.elimTorsion_eq_torsionCoef
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_c2.hex_4e.Def_ChapterQgVielbeinModeInstance
import Definitions.hex_75.hex_4b.Def_ChapterQgContinuumModeInstance
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_4f.hex_6d.Def_ChapterA4
import Mathlib
import Definitions.hex_fb.hex_be.Def_ChapterQgFourierElimination
import Definitions.hex_1f.hex_83.Def_ChapterQgOuterFockFlow



open BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.QgVielbeinModeInstance BookProof.QgContinuumModeInstance
open BookProof.FarisLavine BookProof.QgOuterFockCoreFL

noncomputable section

theorem BookProof.QgFourierElim.elimTorsion_eq_torsionCoef (k : Mom) (mu nu i : Fin 3) (z : CMode) :
    elimTorsion k mu nu i z = if z.1 = k then torsionCoef k mu nu i z else 0 := by sorry
