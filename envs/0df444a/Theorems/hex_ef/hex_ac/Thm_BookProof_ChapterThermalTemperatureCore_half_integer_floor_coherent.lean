-- Prove2me | Theorems.hex_ef.hex_ac.Thm_BookProof_ChapterThermalTemperatureCore_half_integer_floor_coherent
-- name    : BookProof.ChapterThermalTemperatureCore.half_integer_floor_coherent
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T16:25:04.645189+00:00
-- url     : https://prove2.me/theorems/efaca72f-f703-42f4-bdeb-6709669356b9
-- title:
--   `BookProof.ChapterThermalTemperatureCore.half_integer_floor_coherent` {lam : ℝ} (h : 0 ≤ lam) : 1 / 2 ≤ ∑' n : ℕ, ((n : ℝ) + 1 / 2) * coherentOccupation lam n
-- statement:
--   Prove the following Lean 4 theorem from `ChapterThermalTemperatureCore`.
--
--   `BookProof.ChapterThermalTemperatureCore.half_integer_floor_coherent` {lam : ℝ} (h : 0 ≤ lam) : 1 / 2 ≤ ∑' n : ℕ, ((n : ℝ) + 1 / 2) * coherentOccupation lam n
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterThermalTemperatureCore.half_integer_floor_coherent`.

-- Generated from ChapterThermalTemperatureCore.lean — theorem BookProof.ChapterThermalTemperatureCore.half_integer_floor_coherent
import Definitions.hex_4a.hex_08.Def_ChapterCoherentTemperature
import Definitions.hex_ce.hex_d4.Def_ChapterBoseEinstein
import Mathlib
import Definitions.hex_80.hex_2c.Def_ChapterThermalTemperatureCore
import Definitions.hex_22.hex_36.Def_ChapterCoherentOccupation
open BookProof.ChapterCoherentOccupation
open BookProof.ChapterThermalTemperatureCore


noncomputable section


open BookProof.ChapterCoherentTemperature BookProof.ChapterCoherentOccupation
open BookProof.ChapterBoseEinstein

variable {r : ℝ}

theorem BookProof.ChapterThermalTemperatureCore.half_integer_floor_coherent {lam : ℝ} (h : 0 ≤ lam) :
    1 / 2 ≤ ∑' n : ℕ, ((n : ℝ) + 1 / 2) * coherentOccupation lam n := by sorry
