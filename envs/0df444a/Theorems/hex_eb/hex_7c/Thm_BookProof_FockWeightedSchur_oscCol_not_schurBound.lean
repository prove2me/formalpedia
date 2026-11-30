-- Prove2me | Theorems.hex_eb.hex_7c.Thm_BookProof_FockWeightedSchur_oscCol_not_schurBound
-- name    : BookProof.FockWeightedSchur.oscCol_not_schurBound
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T10:46:47.976336+00:00
-- url     : https://prove2.me/theorems/eb7c1936-674e-4021-8a1f-fd6a7d08662d
-- title:
--   `BookProof.FockWeightedSchur.oscCol_not_schurBound` (K : ℝ) : ¬ SchurBound oscCol K
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockWeightedSchurEsa`.
--
--   `BookProof.FockWeightedSchur.oscCol_not_schurBound` (K : ℝ) : ¬ SchurBound oscCol K
--
--   Formalization note: Lean 4 identifier `BookProof.FockWeightedSchur.oscCol_not_schurBound`.

-- Generated from ChapterFockWeightedSchurEsa.lean — theorem BookProof.FockWeightedSchur.oscCol_not_schurBound
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_02.hex_3e.Def_ChapterCoreBoundsEsa
import Definitions.hex_5a.hex_c8.Def_ChapterFockSchurEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_d8.hex_60.Def_ChapterFockWeightedSchurEsaPromoted
import Definitions.hex_d8.hex_60.Def_ChapterFockWeightedSchurEsaPromoted
open BookProof.FockWeightedSchur



open BookProof.FockSecondQuantization BookProof.CoreBounds BookProof.FockSchur
open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {w : ℕ → ℝ}
variable {col : ℕ → (ℕ →₀ ℂ)} {K B : ℝ}

theorem BookProof.FockWeightedSchur.oscCol_not_schurBound (K : ℝ) : ¬ SchurBound oscCol K := by sorry
