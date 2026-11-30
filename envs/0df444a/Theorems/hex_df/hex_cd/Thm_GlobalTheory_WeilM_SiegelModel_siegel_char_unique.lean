-- Prove2me | Theorems.hex_df.hex_cd.Thm_GlobalTheory_WeilM_SiegelModel_siegel_char_unique
-- name    : GlobalTheory.WeilM.SiegelModel.siegel_char_unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:21:42.288008+00:00
-- url     : https://prove2.me/theorems/dfcd987f-fb55-5e1a-88b4-a83c13be3b4a
-- title:
--   Siegel Model: siegel char unique
-- statement:
--   The Siegel Model construction uses the siegel char unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L561-L569
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L561-L569

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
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
variable {R : Type} [CommRing R] [Invertible (2 : R)] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ]
omit [DecidableEq α]

theorem GlobalTheory.WeilM.SiegelModel.siegel_char_unique {C : TestClass R} (hC : HasDiagForm C κ) {ψ : AddChar R ℂ} {ξ : E} (hq : IsQuad c ξ)
    {JA : Matrix α α E} {JB : Matrix Unit Unit E} {d : Darboux (symp c ξ JA JB) κ}
    {dd : Darboux (symp c ξ JA (dbl JB)) (κ ⊕ κ)} (h : IsDblCoord c ξ JA JB d dd) {χ χ' : Eˣ →* Circle}
    {om : UG c (dbl JB) →* Module.End ℂ ((κ ⊕ κ → R) → ℂ)}
    (h1 : SiegelRule c C ψ ξ JA (dbl JB) dd χ (diagCols Unit) om)
    (h2 : SiegelRule c C ψ ξ JA (dbl JB) dd χ' (diagCols Unit) om) : χ = χ' := by sorry
