-- Prove2me | solution 1 for mme_schonhage_direct_sum
-- status  : ACCEPTED   (sketch)
-- author  : @Shuze Chen
-- created : 2026-05-28T20:38:33.255431+00:00
-- url     : https://prove2.me/submissions/d80e0dec-69aa-4e79-a8eb-a01737d3b76e

import Mathlib.Data.Fin.VecNotation
import Theorems.hex_0a.hex_05.Thm_mme_schonhage_direct_sum
import Theorems.hex_15.hex_15.Thm_mme_degenerates_asymptoticRank_le
import Theorems.hex_67.hex_83.Thm_mme_schonhage_degenerates

open MME

universe u

/-! # Sketch: `AR(⟨4,1,4⟩ ⊕ ⟨1,9,1⟩) ≤ 17`

Decomposition of `mme_schonhage_direct_sum` into:

  * `mme_schonhage_degenerates`          — the explicit order-2 degeneration witnessing
    border rank `≤ 17` (Schönhage's construction);
  * `mme_degenerates_asymptoticRank_le`  — degeneration (border rank `≤ r`) bounds
    asymptotic rank by `r`.

The sketch packages the order-2 degeneration as a `Degenerates` witness and feeds it to
the border-rank ⇒ asymptotic-rank bound. -/

theorem solution {K : Type u} [Field K] :
    tensorAsymptoticRank (TensorObj.bigAdd ![MMObj K 4 1 4, MMObj K 1 9 1]) ≤ 17 := by
  exact_mod_cast mme_degenerates_asymptoticRank_le ⟨2, mme_schonhage_degenerates⟩
