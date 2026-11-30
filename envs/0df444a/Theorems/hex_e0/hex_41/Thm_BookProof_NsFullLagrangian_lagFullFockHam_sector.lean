-- Prove2me | Theorems.hex_e0.hex_41.Thm_BookProof_NsFullLagrangian_lagFullFockHam_sector
-- name    : BookProof.NsFullLagrangian.lagFullFockHam_sector
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-03T22:24:55.021636+00:00
-- url     : https://prove2.me/theorems/e041d9b6-015e-4ac6-a303-96f37439d79d
-- title:
--   `BookProof.NsFullLagrangian.lagFullFockHam_sector` (lam lam' mu gg : ℝ) (x : lagFockCore) (n : ℕ) : ((lagFullFockHam lam lam' mu gg x : lagFockSpace) : ∀ n : ℕ, L2d (n * 36)) n = l
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesFullLagrangianFock`.
--
--   `BookProof.NsFullLagrangian.lagFullFockHam_sector` (lam lam' mu gg : ℝ) (x : lagFockCore) (n : ℕ) : ((lagFullFockHam lam lam' mu gg x : lagFockSpace) : ∀ n : ℕ, L2d (n * 36)) n = lagSectorHam lam lam' mu gg n ⟨((x : lagFockSpace) : ∀ n : ℕ, L2d (n * 36)) n, x.2.2 n⟩
--
--   Formalization note: Lean 4 identifier `BookProof.NsFullLagrangian.lagFullFockHam_sector`.

-- Generated from ChapterNavierStokesFullLagrangianFock.lean — theorem BookProof.NsFullLagrangian.lagFullFockHam_sector
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_81.hex_7f.Def_ChapterQg3DGaugeFarisLavine
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_4e.hex_03.Def_ChapterNavierStokesFullLagrangianFock
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_16.hex_45.Def_ChapterLeafGaps
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
open BookProof.HermiteProductCore



open MvPolynomial
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs BookProof.FriedrichsExtension
open BookProof.HermiteProductCore BookProof.FarisLavine BookProof.DirectSumEsa
open BookProof.QgOuterFock BookProof.StoneBridge BookProof.QgOuterFockFL
open BookProof.QgOuterFockInteractionFL
open BookProof.ChapterStoneResolvent

noncomputable section

variable {n : ℕ}

theorem BookProof.NsFullLagrangian.lagFullFockHam_sector (lam lam' mu gg : ℝ) (x : lagFockCore) (n : ℕ) :
    ((lagFullFockHam lam lam' mu gg x : lagFockSpace) : ∀ n : ℕ, L2d (n * 36)) n
      = lagSectorHam lam lam' mu gg n
        ⟨((x : lagFockSpace) : ∀ n : ℕ, L2d (n * 36)) n, x.2.2 n⟩ := by sorry
