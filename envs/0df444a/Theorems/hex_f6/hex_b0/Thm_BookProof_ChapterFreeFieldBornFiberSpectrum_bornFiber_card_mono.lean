-- Prove2me | Theorems.hex_f6.hex_b0.Thm_BookProof_ChapterFreeFieldBornFiberSpectrum_bornFiber_card_mono
-- name    : BookProof.ChapterFreeFieldBornFiberSpectrum.bornFiber_card_mono
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:29:42.64774+00:00
-- url     : https://prove2.me/theorems/f6b068f7-c62d-46df-b54c-55065ec825d7
-- title:
--   `BookProof.ChapterFreeFieldBornFiberSpectrum.bornFiber_card_mono` {p q : ↥(stdSimplex ℝ (Fin n))} (h : posSupport (p : Fin n → ℝ) ⊆ posSupport (q : Fin n → ℝ)) : Nat.card ↥(bornMap
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornFiberSpectrum`.
--
--   `BookProof.ChapterFreeFieldBornFiberSpectrum.bornFiber_card_mono` {p q : ↥(stdSimplex ℝ (Fin n))} (h : posSupport (p : Fin n → ℝ) ⊆ posSupport (q : Fin n → ℝ)) : Nat.card ↥(bornMapSphere n ⁻¹' {p}) ≤ Nat.card ↥(bornMapSphere n ⁻¹' {q})
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornFiberSpectrum.bornFiber_card_mono`.

-- Generated from ChapterFreeFieldBornFiberSpectrum.lean — theorem BookProof.ChapterFreeFieldBornFiberSpectrum.bornFiber_card_mono
import Definitions.hex_b6.hex_03.Def_ChapterFreeFieldBorn
import Definitions.hex_0f.hex_4e.Def_ChapterFreeFieldBornSurj
import Definitions.hex_46.hex_cb.Def_ChapterFreeFieldBornCont
import Definitions.hex_e5.hex_ba.Def_ChapterFreeFieldBornQuotient
import Definitions.hex_da.hex_56.Def_ChapterFreeFieldBornFiberCardGeneral
import Definitions.hex_37.hex_b0.Def_ChapterFreeFieldBornFiberTwo
import Definitions.hex_ac.hex_51.Def_ChapterFreeFieldBornFiberBounds
import Mathlib
import Definitions.hex_19.hex_d6.Def_ChapterFreeFieldBornFiberSpectrum
open BookProof.ChapterFreeFieldBornFiberSpectrum


open MeasureTheory
open BookProof.ChapterFreeFieldBorn BookProof.ChapterFreeFieldBornSurj
open BookProof.ChapterFreeFieldBornCont BookProof.ChapterFreeFieldBornQuotient
open BookProof.ChapterFreeFieldBornFiberCardGeneral
open BookProof.ChapterFreeFieldBornFiberTwo
open BookProof.ChapterFreeFieldBornFiberBounds


variable {n : ℕ}

theorem BookProof.ChapterFreeFieldBornFiberSpectrum.bornFiber_card_mono {p q : ↥(stdSimplex ℝ (Fin n))}
    (h : posSupport (p : Fin n → ℝ) ⊆ posSupport (q : Fin n → ℝ)) :
    Nat.card ↥(bornMapSphere n ⁻¹' {p}) ≤ Nat.card ↥(bornMapSphere n ⁻¹' {q}) := by sorry
