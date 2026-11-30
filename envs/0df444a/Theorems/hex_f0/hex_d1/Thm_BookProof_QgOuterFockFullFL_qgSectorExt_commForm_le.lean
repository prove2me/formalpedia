-- Prove2me | Theorems.hex_f0.hex_d1.Thm_BookProof_QgOuterFockFullFL_qgSectorExt_commForm_le
-- name    : BookProof.QgOuterFockFullFL.qgSectorExt_commForm_le
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-18T13:54:34.694454+00:00
-- url     : https://prove2.me/theorems/f0d10fe2-9de2-46fa-a3ec-8fdbc9dc7648
-- title:
--   `BookProof.QgOuterFockFullFL.qgSectorExt_commForm_le` (n : ℕ) (u : (harmFried (n * 84)).dom) : |commForm (qgSectorExt n) (harmFried (n * 84)).op u| ≤ qgFLc * quadForm (harmFried (n
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgOuterFockFullFL`.
--
--   `BookProof.QgOuterFockFullFL.qgSectorExt_commForm_le` (n : ℕ) (u : (harmFried (n * 84)).dom) : |commForm (qgSectorExt n) (harmFried (n * 84)).op u| ≤ qgFLc * quadForm (harmFried (n * 84)).op u
--
--   Formalization note: Lean 4 identifier `BookProof.QgOuterFockFullFL.qgSectorExt_commForm_le`.

-- Generated from ChapterQgOuterFockFullFL.lean — theorem BookProof.QgOuterFockFullFL.qgSectorExt_commForm_le
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_81.hex_f7.Def_ChapterQg3DGaugeEsa
import Definitions.hex_58.hex_53.Def_ChapterQuantumGravity3DGauge
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_92.hex_6c.Def_ChapterSqSumFarisLavine
import Mathlib
import Definitions.hex_15.hex_b3.Def_ChapterQgOuterFockFullFL
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
open BookProof.HermiteProductCore
open BookProof.QgOuterFockFL
open BookProof.QgOuterFockFullFL



open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.QgHermiteOscillator BookProof.FarisLavine
open BookProof.QgOuterFock BookProof.QgOuterFockFL BookProof.QgOuterFockCoreFL
open BookProof.Qg3DGaugeEsa BookProof.QuantumGravity3DGauge
open BookProof.GaussCoreQuadBounds BookProof.SqSumFarisLavine
open Filter Topology

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem BookProof.QgOuterFockFullFL.qgSectorExt_commForm_le (n : ℕ) (u : (harmFried (n * 84)).dom) :
    |commForm (qgSectorExt n) (harmFried (n * 84)).op u|
      ≤ qgFLc * quadForm (harmFried (n * 84)).op u := by sorry
