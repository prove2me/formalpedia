-- Prove2me | Theorems.hex_e9.hex_f1.Thm_BookProof_FockSchur_up_apply_prime
-- name    : BookProof.FockSchur.up_apply_prime
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T08:04:23.057548+00:00
-- url     : https://prove2.me/theorems/e9f1ebaa-677c-4d80-89f4-7284070204a7
-- title:
--   BookProof.FockSchur.up_apply'
-- statement:
--   BookProof.FockSchur.up_apply'

-- Generated from ChapterFockSchurEsa.lean — theorem BookProof.FockSchur.up_apply'
import Definitions.hex_02.hex_3e.Def_ChapterCoreBoundsEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Mathlib
import Definitions.hex_5a.hex_c8.Def_ChapterFockSchurEsa
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_5a.hex_fc.Def_ChapterFockWeightedSchurEsa
import Definitions.hex_1b.hex_b6.Def_ChapterSirkBandLedger
open BookProof.FockSecondQuantization
open BookProof.FockSchur



open BookProof.FockSecondQuantization BookProof.CoreBounds
open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent
open BookProof.YangMillsFriedrichs

noncomputable section

theorem BookProof.FockSchur.up_apply_prime (j : ℕ) (α : Conf) (i : ℕ) : up j α i = α i + if i = j then 1 else 0 := by sorry
