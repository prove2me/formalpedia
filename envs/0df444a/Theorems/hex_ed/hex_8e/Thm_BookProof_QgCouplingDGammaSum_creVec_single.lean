-- Prove2me | Theorems.hex_ed.hex_8e.Thm_BookProof_QgCouplingDGammaSum_creVec_single
-- name    : BookProof.QgCouplingDGammaSum.creVec_single
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T10:18:13.697972+00:00
-- url     : https://prove2.me/theorems/ed8e6eda-f9f1-4776-9f40-8230065d067d
-- title:
--   `BookProof.QgCouplingDGammaSum.creVec_single` (k : ℕ) (z : ℂ) (x : FockAlg) : creVec (Finsupp.single k z) x = z • creA k x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgCouplingDGammaSum`.
--
--   `BookProof.QgCouplingDGammaSum.creVec_single` (k : ℕ) (z : ℂ) (x : FockAlg) : creVec (Finsupp.single k z) x = z • creA k x
--
--   Formalization note: Lean 4 identifier `BookProof.QgCouplingDGammaSum.creVec_single`.

-- Generated from ChapterQgCouplingDGammaSum.lean — theorem BookProof.QgCouplingDGammaSum.creVec_single
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Mathlib
import Definitions.hex_4a.hex_92.Def_ChapterQgCouplingDGammaSum
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockSecondQuantization
open BookProof.QgCouplingDGammaSum



open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.YangMillsFriedrichs

noncomputable section

variable {ι : Type*}

theorem BookProof.QgCouplingDGammaSum.creVec_single (k : ℕ) (z : ℂ) (x : FockAlg) :
    creVec (Finsupp.single k z) x = z • creA k x := by sorry
