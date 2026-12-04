-- Prove2me | Theorems.hex_de.hex_fe.Thm_PositivityTheory_ThKF0_Grow_Ht_bd_bilin
-- name    : PositivityTheory.ThKF0.Grow.Ht.bd_bilin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:14:01.875173+00:00
-- url     : https://prove2.me/theorems/defe0e41-bafa-502f-b539-e7cf57fe9363
-- title:
--   Ht: bd bilin
-- statement:
--   The Ht construction uses the bd bilin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowHt.lean#L209-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowHt.lean#L209-L229

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_49.hex_28.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow PositivityTheory.ThKF0.Grow.Ht
open scoped Matrix NNReal ENNReal Classical TensorProduct
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F]
variable {κ : Type} [Fintype κ]
variable {E : Type} [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.ThKF0.Grow.Ht.bd_bilin {A ι : Type} [CommRing A] [Algebra (AF F) A] [Fintype ι] (β : Module.Basis ι (AF F) A) {n d : ℕ}
    (e : Matrix (Fin n) (Fin d) A ≃ₗ[AF F] Pt F κ) : ∃ (m₀ : ℕ) (K : ℝ), 1 ≤ m₀ ∧ 0 ≤ K ∧
      ∀ (M : Matrix (Fin n) (Fin n) A) (N : Matrix (Fin d) (Fin d) A) (s : Pt F κ →ₗ[AF F] Pt F κ) (a b : ℕ) (x y : ℝ),
        0 ≤ x → 0 ≤ y → (∀ w, s w = e (M * e.symm w * Nᵀ)) → (∀ i j k, Sz a x (β.repr (M i j) k)) →
        (∀ i j k, Sz b y (β.repr (N i j) k)) → Bd s (a * b * m₀) (K * (x * y)) := by sorry
