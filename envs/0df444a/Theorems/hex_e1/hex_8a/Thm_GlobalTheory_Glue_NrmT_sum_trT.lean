-- Prove2me | Theorems.hex_e1.hex_8a.Thm_GlobalTheory_Glue_NrmT_sum_trT
-- name    : GlobalTheory.Glue.NrmT.sum_trT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T17:28:12.517638+00:00
-- url     : https://prove2.me/theorems/e18adc48-e931-4916-aacf-a2677b51a752
-- title:
--   Nrm T: sum tr T
-- statement:
--   The Nrm T construction uses the sum tr T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLogDerivQExpansionModPrimePowSlashTPow.lean#L133-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLogDerivQExpansionModPrimePowSlashTPow.lean#L133-L151

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_e4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponents
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLogDerivQExpansionModPrimePowOfTranslationStatement
import Definitions.hex_ff.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionFinsetProdZpowStatement
import Definitions.hex_1c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowUniqueStatement
import Definitions.hex_f8.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowSlashTPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.NrmT
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.Glue.NrmT.sum_trT (L : ℕ) (φ : HahnSeries ℚ Ω) (hφ : ∀ r, φ.coeff r ≠ 0 → (r * L).den = 1) (φ' : HahnSeries ℚ Ω)
    (h' : ∀ r : ℚ, φ'.coeff r = if r.den = 1 then φ.coeff r else 0) :
    ∑ b ∈ Finset.range L, trT ε b φ = HahnSeries.C (L : Ω) * φ' := by sorry
