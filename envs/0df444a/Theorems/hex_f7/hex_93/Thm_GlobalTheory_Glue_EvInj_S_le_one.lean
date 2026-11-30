-- Prove2me | Theorems.hex_f7.hex_93.Thm_GlobalTheory_Glue_EvInj_S_le_one
-- name    : GlobalTheory.Glue.EvInj.S_le_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:02:50.520158+00:00
-- url     : https://prove2.me/theorems/f79313ee-7e6a-59d5-baa7-e4c8e9b7811f
-- title:
--   Ev Inj: S le one
-- statement:
--   The Ev Inj construction uses the S le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvalSeriesCongIffCoeffAndIsUnit.lean#L83-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvalSeriesCongIffCoeffAndIsUnit.lean#L83-L87

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_9c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueLinearDisjointnessCoeffLtOneStatement
import Definitions.hex_e9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElementsStatement
import Definitions.hex_30.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamifiedDivisibilityOfUnramifiedDivisibilityStatement
import Definitions.hex_80.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups NNReal
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.EvInj
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
variable (v : Valuation Ω ℝ≥0)

theorem GlobalTheory.Glue.EvInj.S_le_one (ψ : O0 p →+* Ω) {E F : ℕ} (π : Ω) (κ : Fin F → Ω) (hπ : v π ≤ 1) (hκ : ∀ j, v (κ j) ≤ 1)
    (hψ : ∀ y, v (ψ y) ≤ 1) (b : Fin F → Fin E → Lau p) : v (S ψ π κ b) ≤ 1 := by sorry
