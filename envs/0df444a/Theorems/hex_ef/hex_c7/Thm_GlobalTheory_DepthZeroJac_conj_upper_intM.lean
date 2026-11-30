-- Prove2me | Theorems.hex_ef.hex_c7.Thm_GlobalTheory_DepthZeroJac_conj_upper_intM
-- name    : GlobalTheory.DepthZeroJac.conj_upper_intM
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:49:40.952643+00:00
-- url     : https://prove2.me/theorems/efc7fcb1-932c-58dc-b2c4-9b8a73d0fab8
-- title:
--   Depth Zero Jac: conj upper int M
-- statement:
--   The Depth Zero Jac construction uses the conj upper int M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ApplyMemTwKerOfNormalizer.lean#L444-L455
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ApplyMemTwKerOfNormalizer.lean#L444-L455

import Mathlib
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixRegular
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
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
variable {n s : ℕ} {d : Fin s → ℕ}
variable {e : (Σ a, Fin (d a)) ≃ Fin n} {T : Finset (Fin s)} {c : k} {hc : c ≠ 0}
variable (hc1 : Deep 1 c) (hc2 : Deep (-1) c⁻¹)
include hc1 hc2

theorem GlobalTheory.DepthZeroJac.conj_upper_intM {C : Fin s → ℕ} (hC : ∀ a ∈ T, ∀ b ∉ T, C b ≤ C a) {g : GL (Fin n) k} (hgi : IntM g.val)
    (hg : ∀ i j, ¬ (blk e i ∈ T ∧ blk e j ∉ T) → (g.val - 1) i j = 0) :
    IntM (dia e hc C * g * (dia e hc C)⁻¹).val := by sorry
