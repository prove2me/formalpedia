-- Prove2me | Theorems.hex_e9.hex_28.Thm_BookProof_SmHamiltonian_realCoeff_smFormPoly
-- name    : BookProof.SmHamiltonian.realCoeff_smFormPoly
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T13:58:19.232881+00:00
-- url     : https://prove2.me/theorems/e9284609-9558-478c-ae6e-0501c2c7d134
-- title:
--   `BookProof.SmHamiltonian.realCoeff_smFormPoly` (P : SmParams) (co : Fin 163 → Fin D) (r : SmForm) : RealCoeff (smFormPoly P co r)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmHamiltonian`.
--
--   `BookProof.SmHamiltonian.realCoeff_smFormPoly` (P : SmParams) (co : Fin 163 → Fin D) (r : SmForm) : RealCoeff (smFormPoly P co r)
--
--   Formalization note: Lean 4 identifier `BookProof.SmHamiltonian.realCoeff_smFormPoly`.

-- Generated from ChapterSmHamiltonian.lean — theorem BookProof.SmHamiltonian.realCoeff_smFormPoly
import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Mathlib
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.YangMillsHermite
open BookProof.SmHamiltonian



open MvPolynomial
open BookProof.SmOneParticle
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.FriedrichsExtension

noncomputable section

variable {D : ℕ}

theorem BookProof.SmHamiltonian.realCoeff_smFormPoly (P : SmParams) (co : Fin 163 → Fin D) (r : SmForm) :
    RealCoeff (smFormPoly P co r) := by sorry
