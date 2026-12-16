-- Prove2me | Theorems.hex_fe.hex_ba.Thm_GlobalTheory_T_matched_pair_line_derivative_theta
-- name    : GlobalTheory.T.matched_pair_line_derivative_theta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:40:37.50276+00:00
-- url     : https://prove2.me/theorems/feba6cce-ed60-5d1f-891e-16b926ed1ede
-- title:
--   T: matched pair line derivative theta
-- statement:
--   The T construction uses the matched pair line derivative theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairLineDerivativeThetaStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairLineDerivativeThetaStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ae.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairLineDerivativeTheta
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a1.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairLineDerivativeThetaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.matched_pair_line_derivative_theta : KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf → ∀ γ ∈ Lines σ G.W, ∀ Φ ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁, ∀ Φ₁ : (Fin a' × Fin (a + a') → AF F) → ℂ, (∀ x, HasDerivAt (fun t : ℝ => om' (1, γ (Multiplicative.ofAdd t)) Φ x) (Φ₁ x) 0) → ∃ (m : ℕ) (φ : Fin m → (Fin a' × Fin (a + a') → Af F) → ℂ) (f : ℝ → Fin m → SInf F (Fin a' × Fin (a + a'))) (f₁ : Fin m → SInf F (Fin a' × Fin (a + a'))), (∀ i, φ i ∈ SB (Fin a' × Fin (a + a') → Af F)) ∧ (∀ t : ℝ, om' (1, γ (Multiplicative.ofAdd t)) Φ = ∑ i, pureA F (f t i) (φ i)) ∧ Φ₁ = ∑ i, pureA F (f₁ i) (φ i) ∧ ∀ i, Tendsto (fun t : ℝ => t⁻¹ • (f t i - f 0 i)) (𝓝[≠] 0) (𝓝 (f₁ i)) := by sorry
