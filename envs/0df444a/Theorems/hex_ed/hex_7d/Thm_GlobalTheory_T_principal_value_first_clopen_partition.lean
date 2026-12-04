-- Prove2me | Theorems.hex_ed.hex_7d.Thm_GlobalTheory_T_principal_value_first_clopen_partition
-- name    : GlobalTheory.T.principal_value_first_clopen_partition
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:29:31.537383+00:00
-- url     : https://prove2.me/theorems/ed7d45d5-a58d-58cc-b52c-63f53e014468
-- title:
--   T: principal value first clopen partition
-- statement:
--   The T construction uses the principal value first clopen partition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalValueFirstClopenPartitionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalValueFirstClopenPartitionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_07.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalValueFirstClopenPartition
import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_ba.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalValueFirstClopenPartitionStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.principal_value_first_clopen_partition : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ) (Bf : fullRk k n d →ₗ[ℂ] fullRk k n d →ₗ⋆[ℂ] ℂ) (ι : Type) (s : Finset ι) (Kf : ι → Set (Matrix (Fin n) (Fin d) k)) (B₁ B₂ : Set (Matrix (Fin n) (Fin d) k)), B₁.indicator (1 : Matrix (Fin n) (Fin d) k → ℂ) ∈ fullRk k n d → (∀ i ∈ s, IsClopen (Kf i)) → (↑s : Set ι).PairwiseDisjoint Kf → B₁ = (⋃ i ∈ s, Kf i) → pv Bf B₁ B₂ = ∑ i ∈ s, pv Bf (Kf i) B₂ := by sorry
