-- Prove2me | Theorems.hex_e5.hex_60.Thm_GlobalTheory_T_compact_torus_quotient_invariance
-- name    : GlobalTheory.T.compact_torus_quotient_invariance
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:53:48.929285+00:00
-- url     : https://prove2.me/theorems/e560507c-7122-595b-9586-b17cc58b7ce6
-- title:
--   T: compact torus quotient invariance
-- statement:
--   The T construction uses the compact torus quotient invariance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactTorusQuotientInvarianceStatement.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactTorusQuotientInvarianceStatement.lean#L8-L19

import Mathlib
import Definitions.hex_8a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientInvariance
import Mathlib
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
import Definitions.hex_c2.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientInvarianceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.compact_torus_quotient_invariance : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (T : Type) [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T] [SecondCountableTopology T]
    [T2Space T] [MeasurableSpace T] [BorelSpace T]
    (Q : Subgroup G) (κ : K →* G) (m : T →* G) (δ : T →* ℝ≥0) (μK : Measure K) (μT : Measure T) (μQ : Measure Q),
    IsClosed (Q : Set G) → Continuous κ → Topology.IsClosedEmbedding m → Continuous δ → μK.IsHaarMeasure → μT.IsHaarMeasure → μQ.IsHaarMeasure →
    ∀ hn : (∀ t, ∀ q ∈ Q, (m t)⁻¹ * q * m t ∈ Q),
    (∀ μ : Measure Q, μ.IsHaarMeasure → ∀ t, μ.map (fun q : Q => (⟨(m t)⁻¹ * q * m t, hn t q q.2⟩ : Q)) = δ t • μ) →
    ∀ s, (GlobalTheory.ParabolicCoord.coordMeasure Q κ m δ μQ μT μK).map (fun x => m s * x) = GlobalTheory.ParabolicCoord.coordMeasure Q κ m δ μQ μT μK := by sorry
