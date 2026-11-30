-- Prove2me | Theorems.hex_eb.hex_d9.Thm_GlobalTheory_DetInv_special_fibre_generators
-- name    : GlobalTheory.DetInv.special_fibre_generators
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:16:34.296198+00:00
-- url     : https://prove2.me/theorems/ebd961a6-3556-4bfc-808c-29bbea0ee084
-- title:
--   Det Inv: special fibre generators
-- statement:
--   The Det Inv construction uses the special fibre generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittRepReductionStructure.lean#L10-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittRepReductionStructure.lean#L10-L65

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_f0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformizerSeparableReductionStatement
import Definitions.hex_fd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionUniformizerNilpotentStatement
import Definitions.hex_ca.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CyclicGeneratorsInvariantTopStatement
import Definitions.hex_a6.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRepReductionStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv

theorem GlobalTheory.DetInv.special_fibre_generators : ∀ (p : ℕ) [Fact p.Prime] (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Free ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (h d N : ℕ) (b : Module.Basis (Fin d) ℤ_[p] Λ) (s : ℤ_[p] →+* WittVector p k) (ρ : Λ →+* Matrix (Fin h) (Fin h) (WittVector p k)), (∀ c : ℤ_[p], ρ (algebraMap ℤ_[p] Λ c) = s c • (1 : Matrix (Fin h) (Fin h) (WittVector p k))) → (∀ a : Λ, (ρ a).charpoly = ((LinearMap.mulLeft ℤ_[p] a).charpoly ^ N).map s) → ∃ x : Fin N → Fin h → k, Submodule.span k (Set.range fun ij : Fin N × Fin d => (ρ (b ij.2)).map WittVector.constantCoeff *ᵥ x ij.1) = ⊤ := by sorry
