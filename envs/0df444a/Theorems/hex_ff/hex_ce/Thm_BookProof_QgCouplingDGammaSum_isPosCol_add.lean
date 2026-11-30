-- Prove2me | Theorems.hex_ff.hex_ce.Thm_BookProof_QgCouplingDGammaSum_isPosCol_add
-- name    : BookProof.QgCouplingDGammaSum.isPosCol_add
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T10:20:08.817728+00:00
-- url     : https://prove2.me/theorems/ffcee0bd-360d-4f0b-8068-1a848aa2e00a
-- title:
--   `BookProof.QgCouplingDGammaSum.isPosCol_add` {a b : ℕ → (ℕ →₀ ℂ)} (ha : IsPosCol a) (hb : IsPosCol b) : IsPosCol (fun k => a k + b k)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgCouplingDGammaSum`.
--
--   `BookProof.QgCouplingDGammaSum.isPosCol_add` {a b : ℕ → (ℕ →₀ ℂ)} (ha : IsPosCol a) (hb : IsPosCol b) : IsPosCol (fun k => a k + b k)
--
--   Formalization note: Lean 4 identifier `BookProof.QgCouplingDGammaSum.isPosCol_add`.

-- Generated from ChapterQgCouplingDGammaSum.lean — theorem BookProof.QgCouplingDGammaSum.isPosCol_add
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

theorem BookProof.QgCouplingDGammaSum.isPosCol_add {a b : ℕ → (ℕ →₀ ℂ)} (ha : IsPosCol a) (hb : IsPosCol b) :
    IsPosCol (fun k => a k + b k) := by sorry
