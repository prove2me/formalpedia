-- Prove2me | Theorems.hex_e0.hex_30.Thm_P2M_GlobalTheory_PsType_emb__std_inv_68bae493d6fc
-- name    : P2M_GlobalTheory_PsType_emb__std_inv_68bae493d6fc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:25:24.469707+00:00
-- url     : https://prove2.me/theorems/e030bc0f-67ff-5a54-a3eb-682063e86077
-- title:
--   P2 M Global Theory Ps Type emb  std inv 68bae493d6fc: P2 M Global Theory Ps Type emb  std inv 68bae493d6fc
-- statement:
--   The P2 M Global Theory Ps Type emb  std inv 68bae493d6fc construction uses the P2 M Global Theory Ps Type emb  std inv 68bae493d6fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BlockDiagonalPrincipalSeriesCongruenceSubgroupSp.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BlockDiagonalPrincipalSeriesCongruenceSubgroupSp.lean#L34-L36

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_e6.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BlockDiagonalPrincipalSeriesCongruenceSubgroupSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType Matrix
noncomputable section
open GlobalTheory GlobalTheory.PsType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r t : ℕ}

theorem P2M_GlobalTheory_PsType_emb__std_inv_68bae493d6fc (a : GL (Fin r) k) (b : GL (Fin t) k) :
    (emb₂ k (stdSum (rfl : r + t = r + t)) (a, b))⁻¹ = emb₂ k (stdSum (rfl : r + t = r + t)) (a⁻¹, b⁻¹) := by sorry

alias «GlobalTheory».«PsType».«emb₂_std_inv» := P2M_GlobalTheory_PsType_emb__std_inv_68bae493d6fc
