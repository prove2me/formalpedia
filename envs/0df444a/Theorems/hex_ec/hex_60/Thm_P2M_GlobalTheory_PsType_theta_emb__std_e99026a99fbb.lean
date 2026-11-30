-- Prove2me | Theorems.hex_ec.hex_60.Thm_P2M_GlobalTheory_PsType_theta_emb__std_e99026a99fbb
-- name    : P2M_GlobalTheory_PsType_theta_emb__std_e99026a99fbb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:29:56.626251+00:00
-- url     : https://prove2.me/theorems/ec602ae5-4225-5b33-a219-1334a4d8d553
-- title:
--   P2 M Global Theory Ps Type theta emb  std e99026a99fbb: P2 M Global Theory Ps Type theta emb  std e99026a99fbb
-- statement:
--   The P2 M Global Theory Ps Type theta emb  std e99026a99fbb construction uses the P2 M Global Theory Ps Type theta emb  std e99026a99fbb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeCharacterBlockDiagonal.lean#L202-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeCharacterBlockDiagonal.lean#L202-L223

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_de.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingPrincipalMinorMulModConductorStatement
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterBlockDiagonal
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
open GlobalTheory.PsType.BlockTheta

theorem P2M_GlobalTheory_PsType_theta_emb__std_e99026a99fbb : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (ψ : Fin (r + t) → kˣ →* ℂˣ), Ordered ψ → ∀ a ∈ grp (fun i => ψ (Fin.castAdd t i)), ∀ b ∈ grp (fun i => ψ (Fin.natAdd r i)), theta ψ (emb₂ k (stdSum (rfl : r + t = r + t)) (a, b)) = theta (fun i => ψ (Fin.castAdd t i)) a * theta (fun i => ψ (Fin.natAdd r i)) b := by sorry

alias «GlobalTheory».«PsType».«theta_emb₂_std» := P2M_GlobalTheory_PsType_theta_emb__std_e99026a99fbb
