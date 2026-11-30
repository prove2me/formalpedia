-- Prove2me | Theorems.hex_eb.hex_65.Thm_GlobalTheory_FiniteAdelicUnimod_exists_split_tensor
-- name    : GlobalTheory.FiniteAdelicUnimod.exists_split_tensor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:47:14.882131+00:00
-- url     : https://prove2.me/theorems/eb658a71-2aa2-5c45-aff3-b9763556417a
-- title:
--   Finite Adelic Unimod: exists split tensor
-- statement:
--   The Finite Adelic Unimod construction uses the exists split tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiniteAdelicUnitaryGroupStabilizersUnimodular.lean#L69-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiniteAdelicUnitaryGroupStabilizersUnimodular.lean#L69-L104

import Mathlib
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_50.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ArchimedeanUnitaryGroupStabilisersUnimodular
import Definitions.hex_a2.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdelicUnitaryGroupStabilizersUnimodular
import Theorems.hex_05.hex_8c.Thm_GlobalTheory_AdelicPointsUnimod_exists_compact_subring
import Theorems.hex_06.hex_79.Thm_GlobalTheory_AdelicPointsUnimod_exists_split_tensor
import Theorems.hex_68.hex_5e.Thm_GlobalTheory_AdelicPointsUnimod_exists_sum_tmul
import Theorems.hex_dd.hex_80.Thm_GlobalTheory_AdelicPointsUnimod_isCompact_congSub
import Theorems.hex_3f.hex_73.Thm_GlobalTheory_AdelicPointsUnimod_isCompact_intAd
import Theorems.hex_92.hex_72.Thm_GlobalTheory_AdelicPointsUnimod_modular_of_mem_compact
import Theorems.hex_0c.hex_f1.Thm_GlobalTheory_AdelicUnimod_exists_split_tensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicUnimod
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure
open Formalism.UG (UJ cT intAd)
open scoped TensorProduct NNReal ENNReal Pointwise RestrictedProduct
noncomputable section
open GlobalTheory GlobalTheory.FiniteAdelicUnimod
open GlobalTheory.AdelicPointsUnimod (exists_sum_tmul exists_compact_subring congSub isCompact_congSub
  modular_of_mem_compact isCompact_intAd)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.FiniteAdelicUnimod.exists_split_tensor (σ : E →ₐ[F] E) {δ : E} (hδ : δ ≠ 0) (hσδ : σ δ = -δ) {κ : Type} [Finite κ]
    (C : NonUnitalSubring (Af F ⊗[F] E)) (hC : ∀ r ∈ intAd F, ∀ β : 𝓞 E, r ⊗ₜ[F] (β : E) ∈ C)
    (x : κ → Af F ⊗[F] E) : ∃ (B : Type) (_ : CommRing B) (σ' : B →+* B) (π : Af F ⊗[F] E →+* B)
      (e : Af F ⊗[F] E), (∀ x, π (sigR (Af F) σ x) = σ' (π x)) ∧ Function.Surjective π ∧ π e = 1 ∧
      (∀ x, π x = 0 → e * x = 0) ∧ sigR (Af F) σ e = e ∧ Generic σ' ∧ ∀ k, (1 - e) * x k ∈ C := by sorry
