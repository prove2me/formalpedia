-- Prove2me | Theorems.hex_e3.hex_8a.Thm_GlobalTheory_PMon_ResR_unitM_U0_of_unitM
-- name    : GlobalTheory.PMon.ResR.unitM_U0_of_unitM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:25:05.765585+00:00
-- url     : https://prove2.me/theorems/e38a872e-5bc1-55ca-8b51-329bc81ca7ee
-- title:
--   Res R: unit M U0 of unit M
-- statement:
--   The Res R construction uses the unit M U0 of unit M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsBdRPlusUnitMatrixRestrictionLatticeMatrix.lean#L32-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsBdRPlusUnitMatrixRestrictionLatticeMatrix.lean#L32-L44

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_29.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDetResMat
import Definitions.hex_bf.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBdRPlusUnitMatrixRestrictionLatticeMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.PMon.ResR TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.ResR
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}

theorem GlobalTheory.PMon.ResR.unitM_U0_of_unitM : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (r : ℕ) (ω : Fin r → ↥(MaximalUnramifiedExtension l))
    (hdet : (frobMat ω).det ≠ 0) (n : Type) [Fintype n] [DecidableEq n] (U : Fin r → GL n P.R.BdR),
    (∀ m, UnitM P (U m)) → UnitM P (U0 P ω hdet U) := by sorry
