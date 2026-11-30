-- Prove2me | Theorems.hex_fd.hex_26.Thm_BookProof_QgOuterFockFL_harmFried_op_core
-- name    : BookProof.QgOuterFockFL.harmFried_op_core
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T19:45:45.670669+00:00
-- url     : https://prove2.me/theorems/fd2686e3-60a5-4eb3-b084-6cebef2d733f
-- title:
--   `BookProof.QgOuterFockFL.harmFried_op_core` (d : ℕ) (p : polyGaussCore (d := d)) (h : (p : L2d d) ∈ (harmFried d).dom) : (harmFried d).op ⟨(p : L2d d), h⟩ = harmCore p
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgOuterFockFarisLavine`.
--
--   `BookProof.QgOuterFockFL.harmFried_op_core` (d : ℕ) (p : polyGaussCore (d := d)) (h : (p : L2d d) ∈ (harmFried d).dom) : (harmFried d).op ⟨(p : L2d d), h⟩ = harmCore p
--
--   Formalization note: Lean 4 identifier `BookProof.QgOuterFockFL.harmFried_op_core`.

-- Generated from ChapterQgOuterFockFarisLavine.lean — theorem BookProof.QgOuterFockFL.harmFried_op_core
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Mathlib
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
open BookProof.HermiteProductCore
open BookProof.QgHermiteOscillator
open BookProof.QgOuterFockFL


open scoped ENNReal


open BookProof.FarisLavine
open BookProof.DirectSumEsa
open BookProof.QgOuterFock
open BookProof.YangMillsFriedrichs
open BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom
open BookProof.HashimotoShiftInvert
open BookProof.QgHermiteOscillator
open BookProof.HermiteProductCore

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)]
variable (C : ∀ i, Comparison (G i))
variable (H : ∀ i, (C i).dom →ₗ[ℂ] G i)
variable {C H}

theorem BookProof.QgOuterFockFL.harmFried_op_core (d : ℕ) (p : polyGaussCore (d := d))
    (h : (p : L2d d) ∈ (harmFried d).dom) :
    (harmFried d).op ⟨(p : L2d d), h⟩ = harmCore p := by sorry
