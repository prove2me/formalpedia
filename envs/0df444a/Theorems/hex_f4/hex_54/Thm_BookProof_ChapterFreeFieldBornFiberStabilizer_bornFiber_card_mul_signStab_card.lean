-- Prove2me | Theorems.hex_f4.hex_54.Thm_BookProof_ChapterFreeFieldBornFiberStabilizer_bornFiber_card_mul_signStab_card
-- name    : BookProof.ChapterFreeFieldBornFiberStabilizer.bornFiber_card_mul_signStab_card
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:31:04.404989+00:00
-- url     : https://prove2.me/theorems/f454e2cd-d037-450c-abfa-f2098c23659b
-- title:
--   `BookProof.ChapterFreeFieldBornFiberStabilizer.bornFiber_card_mul_signStab_card` (x : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) : Nat.card ↥(bornMapSphere n ⁻¹' {bornMapSp
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornFiberStabilizer`.
--
--   `BookProof.ChapterFreeFieldBornFiberStabilizer.bornFiber_card_mul_signStab_card` (x : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) : Nat.card ↥(bornMapSphere n ⁻¹' {bornMapSphere n x}) * (signStab (x : EuclideanSpace ℝ (Fin n))).card = 2 ^ n
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornFiberStabilizer.bornFiber_card_mul_signStab_card`.

-- Generated from ChapterFreeFieldBornFiberStabilizer.lean — theorem BookProof.ChapterFreeFieldBornFiberStabilizer.bornFiber_card_mul_signStab_card
import Definitions.hex_b6.hex_03.Def_ChapterFreeFieldBorn
import Definitions.hex_e5.hex_ba.Def_ChapterFreeFieldBornQuotient
import Definitions.hex_3c.hex_9f.Def_ChapterFreeFieldBornSignGauge
import Definitions.hex_da.hex_56.Def_ChapterFreeFieldBornFiberCardGeneral
import Definitions.hex_ac.hex_51.Def_ChapterFreeFieldBornFiberBounds
import Mathlib
import Definitions.hex_60.hex_5d.Def_ChapterFreeFieldBornFiberStabilizer
open BookProof.ChapterFreeFieldBornFiberStabilizer


open MeasureTheory
open BookProof.ChapterFreeFieldBorn
open BookProof.ChapterFreeFieldBornQuotient
open BookProof.ChapterFreeFieldBornSignGauge
open BookProof.ChapterFreeFieldBornFiberCardGeneral
open BookProof.ChapterFreeFieldBornFiberBounds


variable {n : ℕ}

theorem BookProof.ChapterFreeFieldBornFiberStabilizer.bornFiber_card_mul_signStab_card
    (x : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    Nat.card ↥(bornMapSphere n ⁻¹' {bornMapSphere n x}) *
        (signStab (x : EuclideanSpace ℝ (Fin n))).card = 2 ^ n := by sorry
