-- Prove2me | Theorems.hex_f4.hex_d7.Thm_GlobalTheory_OrbDesc_dsum_eq_zero_of_fibre_sums
-- name    : GlobalTheory.OrbDesc.dsum_eq_zero_of_fibre_sums
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:26:21.0804+00:00
-- url     : https://prove2.me/theorems/f4d745ee-bf22-5197-82d7-41c014cc7dd3
-- title:
--   Orb Desc: dsum eq zero of fibre sums
-- statement:
--   The Orb Desc construction uses the dsum eq zero of fibre sums property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DsumEqZeroOfFibreSums.lean#L183-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DsumEqZeroOfFibreSums.lean#L183-L262

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_1a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemInterConjIff
import Definitions.hex_54.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DsumEqZeroOfFibreSums
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbDesc
variable {H : Type} [Group H]

theorem GlobalTheory.OrbDesc.dsum_eq_zero_of_fibre_sums : ∀ (H : Type) [Group H] (T P N L U : Subgroup H) (Ψ : H → ℂ),
    T ≤ P → N ≤ P → L ≤ P →
    (∀ p ∈ P, ∀ n ∈ N, p * n * p⁻¹ ∈ N) → (∀ s ∈ T, ∀ t ∈ T, s * t = t * s) →
    (∀ t ∈ T, ∀ x, Ψ (t * x) = Ψ x) → (∀ l ∈ L, ∀ x, Ψ (x * l) = Ψ x) → (∀ x, x ∉ P → Ψ x = 0) →
    (∀ x ∈ P, (T ⊓ L.map (MulAut.conj x).toMonoidHom).relIndex
      (T ⊓ (L ⊔ N).map (MulAut.conj x).toMonoidHom) ≠ 0) →
    (∀ m ∈ P, ∑ᶠ q : H ⧸ (N ⊓ L), (if Quotient.out q ∈ N then Ψ (m * Quotient.out q) else 0) = 0) →
    GlobalTheory.OrbDesc.dsum T L U Ψ = 0 := by sorry
