-- Prove2me | Theorems.hex_ea.hex_a4.Thm_GlobalTheory_CycTrace_norm_le_norm_sum
-- name    : GlobalTheory.CycTrace.norm_le_norm_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T06:32:06.121354+00:00
-- url     : https://prove2.me/theorems/eaa40bf2-da8a-5ef8-8d38-685b3f9fd3ca
-- title:
--   Cyc Trace: norm le norm sum
-- statement:
--   The Cyc Trace construction uses the norm le norm sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormSubOnePowTotient.lean#L52-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormSubOnePowTotient.lean#L52-L68

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPowSubOneLe
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CycTrace
open Polynomial

theorem GlobalTheory.CycTrace.norm_le_norm_sum {K ι : Type*} [NormedField K] [IsUltrametricDist K] (s : Finset ι)
    (f : ι → K) (h : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → ‖f i‖ = ‖f j‖ → i = j) {i : ι} (hi : i ∈ s) :
    ‖f i‖ ≤ ‖∑ j ∈ s, f j‖ := by sorry
