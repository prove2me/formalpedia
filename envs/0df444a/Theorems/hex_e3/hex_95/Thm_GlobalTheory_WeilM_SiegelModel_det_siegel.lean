-- Prove2me | Theorems.hex_e3.hex_95.Thm_GlobalTheory_WeilM_SiegelModel_det_siegel
-- name    : GlobalTheory.WeilM.SiegelModel.det_siegel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:21:54.25928+00:00
-- url     : https://prove2.me/theorems/e395fd4c-6489-56f2-8ce7-2202df14fe8f
-- title:
--   Siegel Model: det siegel
-- statement:
--   The Siegel Model construction uses the det siegel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L434-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L434-L464

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Theorems.hex_ec.hex_35.Thm_GlobalTheory_WeilM_det_siegel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix ValuativeRel NumberField
open scoped NNReal Topology
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SiegelModel
variable {R : Type} [CommRing R] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ]

theorem GlobalTheory.WeilM.SiegelModel.det_siegel {JB : Matrix β β E} (hB : IsHerm c JB) (p : UG c (dbl JB)) (t : Matrix β β E)
    (h : ((p : GL (β ⊕ β) E) : Matrix (β ⊕ β) (β ⊕ β) E) * (diagCols β : Matrix (β ⊕ β) β E) =
      (diagCols β : Matrix (β ⊕ β) β E) * t) :
    ((p : GL (β ⊕ β) E) : Matrix (β ⊕ β) (β ⊕ β) E).det * c t.det = t.det := by sorry
