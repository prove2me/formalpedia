-- Prove2me | Theorems.hex_f5.hex_98.Thm_P2M_GlobalTheory_DepthZeroJac_deep_conj__34b4b9cb55a6
-- name    : P2M_GlobalTheory_DepthZeroJac_deep_conj__34b4b9cb55a6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:09:13.433202+00:00
-- url     : https://prove2.me/theorems/f598bca2-c267-55a5-8150-f2dc6cde6fb1
-- title:
--   P2 M Global Theory Depth Zero Jac deep conj  34b4b9cb55a6: P2 M Global Theory Depth Zero Jac deep conj  34b4b9cb55a6
-- statement:
--   The P2 M Global Theory Depth Zero Jac deep conj  34b4b9cb55a6 construction uses the P2 M Global Theory Depth Zero Jac deep conj  34b4b9cb55a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ApplyMemTwKerOfNormalizer.lean#L281-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ApplyMemTwKerOfNormalizer.lean#L281-L286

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
variable {n s : ℕ} {d : Fin s → ℕ} (e : (Σ a, Fin (d a)) ≃ Fin n) {c : k} (hc : c ≠ 0)
variable {e hc}

theorem P2M_GlobalTheory_DepthZeroJac_deep_conj__34b4b9cb55a6 (hc1 : Deep 1 c) (hc2 : Deep (-1) c⁻¹) {A B : ℕ} {t : ℤ} {x : k} (hx : Deep t x) :
    Deep ((B : ℤ) - A + t) ((c ^ A)⁻¹ * x * c ^ B) := by sorry

alias «GlobalTheory».«DepthZeroJac».«deep_conj'» := P2M_GlobalTheory_DepthZeroJac_deep_conj__34b4b9cb55a6
