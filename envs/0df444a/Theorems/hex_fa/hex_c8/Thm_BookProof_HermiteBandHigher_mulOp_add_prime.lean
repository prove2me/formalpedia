-- Prove2me | Theorems.hex_fa.hex_c8.Thm_BookProof_HermiteBandHigher_mulOp_add_prime
-- name    : BookProof.HermiteBandHigher.mulOp_add_prime
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:07:01.237276+00:00
-- url     : https://prove2.me/theorems/fac8b80b-88b8-4a2e-957c-99f199a4cabc
-- title:
--   BookProof.HermiteBandHigher.mulOp_add'
-- statement:
--   BookProof.HermiteBandHigher.mulOp_add'

-- Generated from ChapterHermiteBandCalculusHigher.lean — theorem BookProof.HermiteBandHigher.mulOp_add'
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Mathlib
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
import Definitions.hex_b1.hex_5d.Def_ChapterF7
open BookProof.ChapterF7
open BookProof.HermiteBandHigher



noncomputable section

open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.YangMillsHermite
open BookProof.NavierStokesFlow.DifferentialL2

variable {d : ℕ}

theorem BookProof.HermiteBandHigher.mulOp_add_prime (f g : MvPolynomial (Fin d) ℂ) : mulOp (f + g) = mulOp f + mulOp g := by sorry
