-- Prove2me | Theorems.hex_fd.hex_ee.Thm_GlobalTheory_CompHt_one_sub_rhoOf_mul
-- name    : GlobalTheory.CompHt.one_sub_rhoOf_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:48:09.270154+00:00
-- url     : https://prove2.me/theorems/fdee5d76-034e-5f18-aa4f-fac6b5ef440a
-- title:
--   Comp Ht: one sub rho Of mul
-- statement:
--   The Comp Ht construction uses the one sub rho Of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AevalEqZeroOfMemConeIdeal.lean#L346-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AevalEqZeroOfMemConeIdeal.lean#L346-L348

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHt
open MvPolynomial NumberField Module Filter Topology GlobalTheory.ChowHt
open scoped ENNReal
variable {ι : Type} [Fintype ι] {N : ℕ}

theorem GlobalTheory.CompHt.one_sub_rhoOf_mul {u' u : ι → Fin N → ℤ} (h : vdm u ≠ 0) :
    (1 - rhoOf u' u) * (vdm u : ℤ) = (vdm u' : ℤ) := by sorry
