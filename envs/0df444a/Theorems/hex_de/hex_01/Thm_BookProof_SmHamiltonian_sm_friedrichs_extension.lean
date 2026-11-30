-- Prove2me | Theorems.hex_de.hex_01.Thm_BookProof_SmHamiltonian_sm_friedrichs_extension
-- name    : BookProof.SmHamiltonian.sm_friedrichs_extension
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T14:13:08.321112+00:00
-- url     : https://prove2.me/theorems/de01a66a-9e6c-40d5-b7da-d8663cdd1188
-- title:
--   `BookProof.SmHamiltonian.sm_friedrichs_extension` (P : SmParams) : ∃ (Dom : Submodule ℂ (L2d 163)) (A : Dom →ₗ[ℂ] L2d 163), IsPositiveSelfAdjointExtension (smHamiltonian P) A
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmHamiltonian`.
--
--   `BookProof.SmHamiltonian.sm_friedrichs_extension` (P : SmParams) : ∃ (Dom : Submodule ℂ (L2d 163)) (A : Dom →ₗ[ℂ] L2d 163), IsPositiveSelfAdjointExtension (smHamiltonian P) A
--
--   Formalization note: Lean 4 identifier `BookProof.SmHamiltonian.sm_friedrichs_extension`.

-- Generated from ChapterSmHamiltonian.lean — theorem BookProof.SmHamiltonian.sm_friedrichs_extension
import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Mathlib
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
open BookProof.HermiteProductCore
open BookProof.YangMillsFriedrichs
open BookProof.SmHamiltonian



open MvPolynomial
open BookProof.SmOneParticle
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.FriedrichsExtension

noncomputable section

variable {D : ℕ}

theorem BookProof.SmHamiltonian.sm_friedrichs_extension (P : SmParams) :
    ∃ (Dom : Submodule ℂ (L2d 163)) (A : Dom →ₗ[ℂ] L2d 163),
      IsPositiveSelfAdjointExtension (smHamiltonian P) A := by sorry
