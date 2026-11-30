-- Prove2me | Theorems.hex_f9.hex_75.Thm_BookProof_QgOuterFockOneParticle_oneParticleOp_off
-- name    : BookProof.QgOuterFockOneParticle.oneParticleOp_off
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:32:43.392111+00:00
-- url     : https://prove2.me/theorems/f9750bf5-3b15-4452-8131-a8a1a80ec228
-- title:
--   `BookProof.QgOuterFockOneParticle.oneParticleOp_off` {a b : ι} (hab : a ≠ b) (hb : b ∉ Q.nbr a) : oneParticleOp W Q a b = 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgOuterFockOneParticle`.
--
--   `BookProof.QgOuterFockOneParticle.oneParticleOp_off` {a b : ι} (hab : a ≠ b) (hb : b ∉ Q.nbr a) : oneParticleOp W Q a b = 0
--
--   Formalization note: Lean 4 identifier `BookProof.QgOuterFockOneParticle.oneParticleOp_off`.

-- Generated from ChapterQgOuterFockOneParticle.lean — theorem BookProof.QgOuterFockOneParticle.oneParticleOp_off
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Mathlib
import Definitions.hex_6c.hex_e6.Def_ChapterQgOuterFockOneParticle
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_1f.hex_83.Def_ChapterQgOuterFockFlow
open BookProof.ScalaronEsa



open MeasureTheory
open BookProof.FarisLavine BookProof.ScalaronEsa
open BookProof.DirectSumEsa BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL

noncomputable section

variable {ι : Type*} [DecidableEq ι] (W : WallPot) (Q : QgModeData ι)

theorem BookProof.QgOuterFockOneParticle.oneParticleOp_off {a b : ι} (hab : a ≠ b) (hb : b ∉ Q.nbr a) :
    oneParticleOp W Q a b = 0 := by sorry
