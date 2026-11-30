-- Prove2me | Theorems.hex_f0.hex_db.Thm_BookProof_QgCouplingDGammaSum_quadForm_dGammaOp_finsetSum
-- name    : BookProof.QgCouplingDGammaSum.quadForm_dGammaOp_finsetSum
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T10:17:49.629719+00:00
-- url     : https://prove2.me/theorems/f0db5ea0-4385-4dc0-9b95-c35876eceb9a
-- title:
--   `BookProof.QgCouplingDGammaSum.quadForm_dGammaOp_finsetSum` (s : Finset ι) (cols : ι → ℕ → (ℕ →₀ ℂ)) (x : lpFiniteModes Conf) : quadForm (dGammaOp (fun k => ∑ i ∈ s, cols i k)) x =
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgCouplingDGammaSum`.
--
--   `BookProof.QgCouplingDGammaSum.quadForm_dGammaOp_finsetSum` (s : Finset ι) (cols : ι → ℕ → (ℕ →₀ ℂ)) (x : lpFiniteModes Conf) : quadForm (dGammaOp (fun k => ∑ i ∈ s, cols i k)) x = ∑ i ∈ s, quadForm (dGammaOp (cols i)) x
--
--   Formalization note: Lean 4 identifier `BookProof.QgCouplingDGammaSum.quadForm_dGammaOp_finsetSum`.

-- Generated from ChapterQgCouplingDGammaSum.lean — theorem BookProof.QgCouplingDGammaSum.quadForm_dGammaOp_finsetSum
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Mathlib
import Definitions.hex_4a.hex_92.Def_ChapterQgCouplingDGammaSum
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
open BookProof.FockSecondQuantization
open BookProof.QgCouplingDGammaSum



open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.YangMillsFriedrichs

noncomputable section

variable {ι : Type*}

theorem BookProof.QgCouplingDGammaSum.quadForm_dGammaOp_finsetSum (s : Finset ι) (cols : ι → ℕ → (ℕ →₀ ℂ))
    (x : lpFiniteModes Conf) :
    quadForm (dGammaOp (fun k => ∑ i ∈ s, cols i k)) x
      = ∑ i ∈ s, quadForm (dGammaOp (cols i)) x := by sorry
