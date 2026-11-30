-- Prove2me | Theorems.hex_ef.hex_8b.Thm_GlobalTheory_LevDer_exists_levDer
-- name    : GlobalTheory.LevDer.exists_levDer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:13:14.893908+00:00
-- url     : https://prove2.me/theorems/ef8ba252-9e9b-4d33-baad-fb3f501f18d7
-- title:
--   Lev Der: exists lev Der
-- statement:
--   The Lev Der construction uses the exists lev Der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDlogDerivationsTowerLevelModIntegral.lean#L30-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDlogDerivationsTowerLevelModIntegral.lean#L30-L135

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_88.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivativeCyclotomicMul
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelEmbeddingInjectiveRangeAdjoinRootsStatement
import Definitions.hex_f5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntPrimeDivRootOfUnitySubOnePowStatement
import Definitions.hex_28.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDlogDerivationsTowerLevelModIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 GlobalTheory.KumDlog Polynomial
noncomputable section
open GlobalTheory GlobalTheory.LevDer
set_option maxHeartbeats 2000000

theorem GlobalTheory.LevDer.exists_levDer : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (T : Tower p Ω) (m : ℕ), 1 ≤ m →
    ∃ dz dq : Ω → Ω, IsDer (Lev T m) dz ∧ IsDer (Lev T m) dq ∧ Vals T m dz dq := by sorry
