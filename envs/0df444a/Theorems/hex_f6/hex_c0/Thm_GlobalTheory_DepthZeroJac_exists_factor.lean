-- Prove2me | Theorems.hex_f6.hex_c0.Thm_GlobalTheory_DepthZeroJac_exists_factor
-- name    : GlobalTheory.DepthZeroJac.exists_factor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:50:22.866083+00:00
-- url     : https://prove2.me/theorems/f6c087d8-a3e9-5d8d-a39c-1ac02e2f360c
-- title:
--   Depth Zero Jac: exists factor
-- statement:
--   The Depth Zero Jac construction uses the exists factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ApplyMemTwKerOfNormalizer.lean#L525-L567
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ApplyMemTwKerOfNormalizer.lean#L525-L567

import Mathlib
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixRegular
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Theorems.hex_db.hex_90.Thm_GlobalTheory_IwahoriInj_exists_factor
import Theorems.hex_1c.hex_68.Thm_GlobalTheory_JHMult_exists_factor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DepthZeroJac
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.StepData GlobalTheory.IwahoriInj ValuativeRel Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n s : ℕ} {d : Fin s → ℕ} {e : (Σ a, Fin (d a)) ≃ Fin n} {T : Finset (Fin s)}

theorem GlobalTheory.DepthZeroJac.exists_factor (hT : ∀ a b : Fin s, a ≤ b → b ∈ T → a ∈ T) {g : GL (Fin n) k}
    (hg : g ∈ unipRad k e ⊓ KO k (Fin n)) :
    ∃ gm gc : GL (Fin n) k, g = gm * gc ∧ gm ∈ unipRad k e ⊓ KO k (Fin n) ∧ gc ∈ KO k (Fin n) ∧
      (∀ i j, ¬ (blk e i ∈ T ↔ blk e j ∈ T) → (gm.val - 1) i j = 0) ∧
      (∀ i j, ¬ (blk e i ∈ T ∧ blk e j ∉ T) → (gc.val - 1) i j = 0) := by sorry
