-- Prove2me | Theorems.hex_e8.hex_c6.Thm_GlobalTheory_KTypeExists_eabV_left
-- name    : GlobalTheory.KTypeExists.eabV_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:04:57.201723+00:00
-- url     : https://prove2.me/theorems/e8c693be-926f-5805-8944-b256667d1b39
-- title:
--   KType Exists: eab V left
-- statement:
--   The KType Exists construction uses the eab V left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactTypeInCompactStableSubmodule.lean#L206-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactTypeInCompactStableSubmodule.lean#L206-L211

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_10.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDerivedActionFiniteDimUnitaryRep
import Definitions.hex_f9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightCompactDominanceOfMemHighestWeightSpan
import Definitions.hex_78.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHighestWeightIrreducibleUnitaryRepU
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.KTypeExists
open Formalism.REAL GlobalTheory.UnitaryDerived GlobalTheory.UnitaryHighestWeight
variable {n : ℕ} {ε : Fin n → Bool} {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
  {F : Matrix (Fin n) (Fin n) ℂ → B}

theorem GlobalTheory.KTypeExists.eabV_left (hs : SmoothOnGV ε F) (hK : ∀ k ∈ Kset ε, ∀ x, inUJ ε x → F (k * x) = F k * F x)
    (a b : Fin n) {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ Kset ε) :
    EabV ε a b F g = F g * EabV ε a b F 1 := by sorry
