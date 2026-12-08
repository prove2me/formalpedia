-- Prove2me | Theorems.hex_e1.hex_f2.Thm_GlobalTheory_CompactOpenIntegers_exists_compact_mat
-- name    : GlobalTheory.CompactOpenIntegers.exists_compact_mat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:23:49.299083+00:00
-- url     : https://prove2.me/theorems/e1f26934-f201-5e7e-92f2-17ecf37d59e1
-- title:
--   Compact Open Integers: exists compact mat
-- statement:
--   The Compact Open Integers construction uses the exists compact mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L237-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L237-L247

import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceAdeleRingNumberField
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Matrix Topology
open scoped TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompactOpenIntegers
variable {S : Type} [CommRing S] {n : Type} [Fintype n] [DecidableEq n]
variable [TopologicalSpace S] [IsTopologicalRing S] {G : Type} [Group G] [TopologicalSpace G]

theorem GlobalTheory.CompactOpenIntegers.exists_compact_mat {Λ : Set (n → S)} (hΛ : IsCompact Λ) {e : S}
    (hy : ∀ j, e • Pi.single j (1 : S) ∈ Submodule.span S Λ) :
    ∃ C : Set (Matrix n n S), IsCompact C ∧ ∀ M : Matrix n n S, cut e M = M → (∀ z ∈ Λ, M *ᵥ z ∈ Λ) → M ∈ C := by sorry
