-- Prove2me | Theorems.hex_db.hex_83.Thm_BookProof_PermSector_permOp_mem_sectorCore
-- name    : BookProof.PermSector.permOp_mem_sectorCore
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T17:08:27.540072+00:00
-- url     : https://prove2.me/theorems/db832b87-c1f4-4c48-9f21-c553eda0dce9
-- title:
--   `BookProof.PermSector.permOp_mem_sectorCore` (n : ℕ) (σ : Equiv.Perm (Fin n)) {x : (Hs.pow n).carrier} (hx : x ∈ sectorCore Hs D₂ D n) : permOp Hs n σ x ∈ sectorCore Hs D₂ D n
-- statement:
--   Prove the following Lean 4 theorem from `ChapterPermutationSectorEsa`.
--
--   `BookProof.PermSector.permOp_mem_sectorCore` (n : ℕ) (σ : Equiv.Perm (Fin n)) {x : (Hs.pow n).carrier} (hx : x ∈ sectorCore Hs D₂ D n) : permOp Hs n σ x ∈ sectorCore Hs D₂ D n
--
--   Formalization note: Lean 4 identifier `BookProof.PermSector.permOp_mem_sectorCore`.

-- Generated from ChapterPermutationSectorEsa.lean — theorem BookProof.PermSector.permOp_mem_sectorCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Mathlib
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_99.hex_63.Def_ChapterGaugeUnconstrainedSpectrum
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
open BookProof.DirectSumEsa
open BookProof.ChapterGaugeUnconstrainedSpectrum
open BookProof.TensorCore
open BookProof.PermSector



open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.GroupAverage BookProof.TensorPerm

noncomputable section

variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier) (A : D₂ →ₗ[ℂ] Hs.carrier)
  (D : Submodule ℂ Hs.carrier)

theorem BookProof.PermSector.permOp_mem_sectorCore (n : ℕ) (σ : Equiv.Perm (Fin n)) {x : (Hs.pow n).carrier}
    (hx : x ∈ sectorCore Hs D₂ D n) : permOp Hs n σ x ∈ sectorCore Hs D₂ D n := by sorry
