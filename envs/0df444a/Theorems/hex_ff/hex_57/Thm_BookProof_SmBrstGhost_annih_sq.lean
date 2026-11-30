-- Prove2me | Theorems.hex_ff.hex_57.Thm_BookProof_SmBrstGhost_annih_sq
-- name    : BookProof.SmBrstGhost.annih_sq
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T12:59:31.057982+00:00
-- url     : https://prove2.me/theorems/ff571df5-2206-414d-8fd5-35280d463328
-- title:
--   `BookProof.SmBrstGhost.annih_sq` {N : ℕ} (i : Fin N) : (annih i : Module.End ℂ (FermiFock N)) * annih i = 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmBrstGhost`.
--
--   `BookProof.SmBrstGhost.annih_sq` {N : ℕ} (i : Fin N) : (annih i : Module.End ℂ (FermiFock N)) * annih i = 0
--
--   Formalization note: Lean 4 identifier `BookProof.SmBrstGhost.annih_sq`.

-- Generated from ChapterSmBrstGhost.lean — theorem BookProof.SmBrstGhost.annih_sq
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_9e.hex_15.Def_ChapterYangMillsSU3
import Mathlib
import Definitions.hex_a0.hex_bb.Def_ChapterSmBrstGhost
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
open BookProof.SmCar
open BookProof.SmBrstGhost



open BookProof.SmCar BookProof.BRSTNilpotent BookProof.YangMillsSU3

noncomputable section

variable {m : ℕ}

theorem BookProof.SmBrstGhost.annih_sq {N : ℕ} (i : Fin N) :
    (annih i : Module.End ℂ (FermiFock N)) * annih i = 0 := by sorry
