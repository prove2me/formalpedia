-- Prove2me | Theorems.hex_f6.hex_aa.Thm_DiscreteGroups_sglob_LConvGenM_dotj_xA_inv
-- name    : DiscreteGroups.sglob.LConvGenM.dotj_xA_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:52:00.538364+00:00
-- url     : https://prove2.me/theorems/f6aa1de7-96b6-4a19-b559-ea16d224f8ab
-- title:
--   LConv Gen M: dotj x A inv
-- statement:
--   The LConv Gen M construction uses the dotj x A inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/TopLeftXAInv.lean#L67-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/TopLeftXAInv.lean#L67-L75

import Definitions.hex_2b.hex_93.Def_Development_DiscreteGroups_GlobalIrreducibility_RankOneTopLeftZero
import Definitions.hex_9f.hex_87.Def_Development_DiscreteGroups_GlobalIrreducibility_TopLeftXAInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenM
variable {k : Type} [Field k] {n : ℕ}
variable (j : ℕ) (hj : j < n) (hj1 : 1 ≤ j) (ξ : Fin n → k) (hξ : ξ (i0 j hj hj1) ≠ 0)
include hξ

theorem DiscreteGroups.sglob.LConvGenM.dotj_xA_inv (c : Fin n → k) :
    dotj j (rowMul j ξ (((xA j hj hj1 ξ hξ)⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)) c = c (i0 j hj hj1) := by sorry
