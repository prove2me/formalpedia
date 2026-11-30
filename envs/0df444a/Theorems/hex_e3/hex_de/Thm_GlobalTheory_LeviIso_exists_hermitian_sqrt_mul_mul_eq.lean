-- Prove2me | Theorems.hex_e3.hex_de.Thm_GlobalTheory_LeviIso_exists_hermitian_sqrt_mul_mul_eq
-- name    : GlobalTheory.LeviIso.exists_hermitian_sqrt_mul_mul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:32:05.494212+00:00
-- url     : https://prove2.me/theorems/e3dea1aa-48dd-51b7-8005-35c691eda8a5
-- title:
--   Levi Iso: exists hermitian sqrt mul mul eq
-- statement:
--   The Levi Iso construction uses the exists hermitian sqrt mul mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsHermitianSqrtInSignedUnitaryGroup.lean#L10-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsHermitianSqrtInSignedUnitaryGroup.lean#L10-L48

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_30.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHermitianSqrtInSignedUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open GlobalTheory GlobalTheory.LeviIso
open scoped MatrixOrder ComplexOrder

theorem GlobalTheory.LeviIso.exists_hermitian_sqrt_mul_mul_eq {n : ℕ} (J C : Matrix (Fin n) (Fin n) ℂ)
    (hJ : J * J = 1) (hJh : Jᴴ = J) (hC : C.det ≠ 0)
    (h : (Cᴴ * C) * J * (Cᴴ * C) = J) :
    ∃ s : Matrix (Fin n) (Fin n) ℂ, IsUnit s.det ∧ sᴴ = s ∧ s * s = Cᴴ * C ∧ s * J * s = J := by sorry
