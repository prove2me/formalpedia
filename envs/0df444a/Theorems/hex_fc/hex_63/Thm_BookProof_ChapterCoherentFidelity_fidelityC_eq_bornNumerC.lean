-- Prove2me | Theorems.hex_fc.hex_63.Thm_BookProof_ChapterCoherentFidelity_fidelityC_eq_bornNumerC
-- name    : BookProof.ChapterCoherentFidelity.fidelityC_eq_bornNumerC
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T21:49:27.820218+00:00
-- url     : https://prove2.me/theorems/fc63a61e-da93-4fce-888f-969dba099162
-- title:
--   `BookProof.ChapterCoherentFidelity.fidelityC_eq_bornNumerC` (q k : EuclideanSpace ℂ (Fin n)) : fidelityC q k = bornNumerC q k
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCoherentFidelity`.
--
--   `BookProof.ChapterCoherentFidelity.fidelityC_eq_bornNumerC` (q k : EuclideanSpace ℂ (Fin n)) : fidelityC q k = bornNumerC q k
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterCoherentFidelity.fidelityC_eq_bornNumerC`.

-- Generated from ChapterCoherentFidelity.lean — theorem BookProof.ChapterCoherentFidelity.fidelityC_eq_bornNumerC
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Mathlib
import Definitions.hex_f7.hex_5a.Def_ChapterCoherentFidelity
import Definitions.hex_65.hex_ea.Def_ChapterCoherentOverlapComplex
open BookProof.ChapterCoherentOverlapComplex
open BookProof.ChapterCoherentFidelity


open scoped BigOperators

noncomputable section


open BookProof.ChapterCoherentOverlapComplex BookProof.ChapterSoftmaxSharpness

variable {n m : ℕ}

theorem BookProof.ChapterCoherentFidelity.fidelityC_eq_bornNumerC (q k : EuclideanSpace ℂ (Fin n)) :
    fidelityC q k = bornNumerC q k := by sorry
