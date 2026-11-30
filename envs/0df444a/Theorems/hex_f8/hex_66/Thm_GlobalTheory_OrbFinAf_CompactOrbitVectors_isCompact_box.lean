-- Prove2me | Theorems.hex_f8.hex_66.Thm_GlobalTheory_OrbFinAf_CompactOrbitVectors_isCompact_box
-- name    : GlobalTheory.OrbFinAf.CompactOrbitVectors.isCompact_box
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:11.678425+00:00
-- url     : https://prove2.me/theorems/f8668656-fc2b-5d6a-b826-fc4ce84b2676
-- title:
--   Compact Orbit Vectors: is Compact box
-- statement:
--   The Compact Orbit Vectors construction uses the is Compact box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactUnitaryAdelicProdLocalCompacts.lean#L13-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactUnitaryAdelicProdLocalCompacts.lean#L13-L38

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_5e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactUnitaryAdelicProdLocalCompacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinAf GlobalTheory.OrbFinAf.CompactOrbitVectors
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.OrbFinAf.CompactOrbitVectors.isCompact_box (K : ∀ v : AwayP p, Set (Qv v)) (hK : ∀ v, IsCompact (K v))
    (h : ∀ᶠ v in Filter.cofinite, K v ⊆ v.1.adicCompletionIntegers ℚ) :
    IsCompact {a : AfP p | ∀ v, AfP.eval v a ∈ K v} := by sorry
