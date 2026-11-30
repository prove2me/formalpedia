-- Prove2me | Theorems.hex_ff.hex_64.Thm_BookProof_SmHamiltonian_RealCoeff_sub_prime
-- name    : BookProof.SmHamiltonian.RealCoeff.sub_prime
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T13:58:11.797371+00:00
-- url     : https://prove2.me/theorems/ff64040a-6c98-4501-9520-c8a1b4cceec7
-- title:
--   BookProof.SmHamiltonian.RealCoeff.sub'
-- statement:
--   BookProof.SmHamiltonian.RealCoeff.sub'

-- Generated from ChapterSmHamiltonian.lean — theorem BookProof.SmHamiltonian.RealCoeff.sub'
import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Mathlib
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.YangMillsHermite
open BookProof.SmHamiltonian



open MvPolynomial
open BookProof.SmOneParticle
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.FriedrichsExtension

noncomputable section

theorem BookProof.SmHamiltonian.RealCoeff.sub_prime {d : ℕ} {p q : MvPolynomial (Fin d) ℂ} (hp : RealCoeff p)
    (hq : RealCoeff q) : RealCoeff (p - q) := by sorry
