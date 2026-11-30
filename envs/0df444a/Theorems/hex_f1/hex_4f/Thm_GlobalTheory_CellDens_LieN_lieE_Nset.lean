-- Prove2me | Theorems.hex_f1.hex_4f.Thm_GlobalTheory_CellDens_LieN_lieE_Nset
-- name    : GlobalTheory.CellDens.LieN.lieE_Nset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:20:10.039304+00:00
-- url     : https://prove2.me/theorems/f14f5f73-78f5-57eb-b532-b696d6095c52
-- title:
--   Lie N: lie E Nset
-- statement:
--   The Lie N construction uses the lie E Nset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LieEntriesUnipotentBesselNCharacterization.lean#L224-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LieEntriesUnipotentBesselNCharacterization.lean#L224-L257

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_a1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalBlockUnitriangularFlag
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_64.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieEntriesUnipotentBesselNCharacterization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal Nat
noncomputable section
open GlobalTheory GlobalTheory.CellDens GlobalTheory.CellDens.LieN
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ENNReal Nat

theorem GlobalTheory.CellDens.LieN.lieE_Nset : ∀ (k r : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool)),
    (x ∈ _root_.Formalism.MainNotions.S.lieE (_root_.Formalism.QuantumDeterminants.Nset k r) ↔ ((_root_.Formalism.MainNotions.S.unrealify x)ᴴ * _root_.Formalism.QuantumDeterminants.Hpk k r + _root_.Formalism.QuantumDeterminants.Hpk k r * _root_.Formalism.MainNotions.S.unrealify x = 0 ∧
      ∀ i j : Fin (2 * r + k + 1),
        _root_.GlobalTheory.CellDens.lev k r j ≤ _root_.GlobalTheory.CellDens.lev k r i →
          _root_.Formalism.MainNotions.S.unrealify x i j = 0)) ∧
    (x ∈ _root_.Formalism.MainNotions.S.lieE (_root_.Formalism.QuantumDeterminants.Nset k r) → NormedSpace.exp (_root_.Formalism.MainNotions.S.unrealify x) ∈ _root_.Formalism.QuantumDeterminants.Nset k r) := by sorry
