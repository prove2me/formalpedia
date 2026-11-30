-- Prove2me | Theorems.hex_e3.hex_b6.Thm_BookProof_FockCubicUnbounded_confAt_injective
-- name    : BookProof.FockCubicUnbounded.confAt_injective
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T11:32:52.439526+00:00
-- url     : https://prove2.me/theorems/e3b68aac-860d-4183-a9ff-ed3e1b15e5fc
-- title:
--   `BookProof.FockCubicUnbounded.confAt_injective` (k : ℕ) {m m' : ℕ} (h : confAt k m = confAt k m') : m = m'
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockCubicUnbounded`.
--
--   `BookProof.FockCubicUnbounded.confAt_injective` (k : ℕ) {m m' : ℕ} (h : confAt k m = confAt k m') : m = m'
--
--   Formalization note: Lean 4 identifier `BookProof.FockCubicUnbounded.confAt_injective`.

-- Generated from ChapterFockCubicUnbounded.lean — theorem BookProof.FockCubicUnbounded.confAt_injective
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_9d.hex_84.Def_ChapterFockFieldPerturbation
import Mathlib
import Definitions.hex_da.hex_a2.Def_ChapterFockCubicUnbounded
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockSecondQuantization
open BookProof.FockCubicUnbounded


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockFieldPerturbation

theorem BookProof.FockCubicUnbounded.confAt_injective (k : ℕ) {m m' : ℕ} (h : confAt k m = confAt k m') : m = m' := by sorry
