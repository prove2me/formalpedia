-- Prove2me | Theorems.hex_e6.hex_54.Thm_P2M_RH_ReciprocityTheory_ChartRestriction_B3_iop_extEmb_8be2a7dde6db4d72
-- name    : P2M_RH_ReciprocityTheory_ChartRestriction_B3_iop_extEmb_8be2a7dde6db4d72
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:30:08.197119+00:00
-- url     : https://prove2.me/theorems/e654a9eb-b18c-454d-be45-2c89894ae425
-- title:
--   P2 M RH Reciprocity Theory Chart Restriction B3 iop ext Emb 8be2a7dde6db4d72: P2 M RH Reciprocity Theory Chart Restriction B3 iop ext Emb 8be2a7dde6db4d72
-- statement:
--   The P2 M RH Reciprocity Theory Chart Restriction B3 iop ext Emb 8be2a7dde6db4d72 construction uses the P2 M RH Reciprocity Theory Chart Restriction B3 iop ext Emb 8be2a7dde6db4d72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ExtensionEmbeddings/ExtEmb.lean#L9-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ExtensionEmbeddings/ExtEmb.lean#L9-L30

import Mathlib
import Definitions.hex_9b.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ExtensionEmbeddings_ExtEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Cardinal
open scoped nonZeroDivisors
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.B3

theorem P2M_RH_ReciprocityTheory_ChartRestriction_B3_iop_extEmb_8be2a7dde6db4d72 {R K L : Type} [Field R] [Field K] [Field L] [IsAlgClosed K]
    [IsAlgClosed L] (f : R →+* K) (g : R →+* L) (hR : #R ≤ ℵ₀) (hK : ℵ₀ < #K) (hKL : #K = #L) :
    ∃ σ : K ≃+* L, ∀ r : R, σ (f r) = g r := by sorry

alias «ReciprocityTheory».«ChartRestriction».«B3».«iop_extEmb» := P2M_RH_ReciprocityTheory_ChartRestriction_B3_iop_extEmb_8be2a7dde6db4d72
