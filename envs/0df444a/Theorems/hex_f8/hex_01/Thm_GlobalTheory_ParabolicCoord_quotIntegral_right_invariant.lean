-- Prove2me | Theorems.hex_f8.hex_01.Thm_GlobalTheory_ParabolicCoord_quotIntegral_right_invariant
-- name    : GlobalTheory.ParabolicCoord.quotIntegral_right_invariant
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:22:31.46361+00:00
-- url     : https://prove2.me/theorems/f8013552-b23d-59d7-82f2-2639627cef0f
-- title:
--   Parabolic Coord: quot Integral right invariant
-- statement:
--   The Parabolic Coord construction uses the quot Integral right invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactTorusGroupMeasureDecomposition.lean#L18-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactTorusGroupMeasureDecomposition.lean#L18-L61

import Mathlib
import Definitions.hex_50.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientMeasureFibration
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
import Definitions.hex_18.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientIntegrationStatement
import Definitions.hex_c2.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientInvarianceStatement
import Definitions.hex_9d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientUnfoldingStatement
import Definitions.hex_ce.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientFubiniStatement
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientMeasureStatement
import Definitions.hex_38.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientEquivarianceStatement
import Definitions.hex_dd.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusGroupMeasureDecomposition
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_cf.hex_73.Thm_GlobalTheory_Orb_HasOrbInt_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
noncomputable section
open GlobalTheory GlobalTheory.ParabolicCoord

theorem GlobalTheory.ParabolicCoord.quotIntegral_right_invariant : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (T : Type) [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T] [SecondCountableTopology T]
    [T2Space T] [MeasurableSpace T] [BorelSpace T]
    (Q : Subgroup G) (κ : K →* G) (m : T →* G) (δ : T →* ℝ≥0) (μK : Measure K) (μT : Measure T),
    IsClosed (Q : Set G) → Continuous κ → Topology.IsClosedEmbedding m → Continuous δ → μK.IsHaarMeasure → μT.IsHaarMeasure →
    (∀ μ : Measure G, μ.IsHaarMeasure → μ.IsMulRightInvariant) →
    (∀ μ : Measure Q, μ.IsHaarMeasure → μ.IsMulRightInvariant) →
    ∀ hn : (∀ t, ∀ q ∈ Q, (m t)⁻¹ * q * m t ∈ Q),
    (∀ μ : Measure Q, μ.IsHaarMeasure → ∀ t, μ.map (fun q : Q => (⟨(m t)⁻¹ * q * m t, hn t q q.2⟩ : Q)) = δ t • μ) →
    (∀ t, m t ∈ Q → t = 1) →
    IsClosed {x : G | ∃ q ∈ Q, ∃ t, x = q * m t} →
    (∀ x : G, ∃ q ∈ Q, ∃ t k, x = q * (m t)⁻¹ * κ k) →
    ∀ f : G → ℂ, Continuous f → (∀ q ∈ Q, ∀ x, f (q * x) = f x) →
    (∀ g, Integrable (fun p : K × T => f ((m p.2)⁻¹ * κ p.1 * g) * ((δ p.2 : ℝ) : ℂ)) (μK.prod μT)) →
    ∀ g, ∫ k, ∫ t, f ((m t)⁻¹ * κ k * g) * ((δ t : ℝ) : ℂ) ∂μT ∂μK = ∫ k, ∫ t, f ((m t)⁻¹ * κ k) * ((δ t : ℝ) : ℂ) ∂μT ∂μK := by sorry
