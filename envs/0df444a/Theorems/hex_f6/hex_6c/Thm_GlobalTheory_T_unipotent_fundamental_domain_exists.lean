-- Prove2me | Theorems.hex_f6.hex_6c.Thm_GlobalTheory_T_unipotent_fundamental_domain_exists
-- name    : GlobalTheory.T.unipotent_fundamental_domain_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:14:42.990259+00:00
-- url     : https://prove2.me/theorems/f66c6f83-3310-5f5a-b87b-dfc9c14f25e3
-- title:
--   T: unipotent fundamental domain exists
-- statement:
--   The T construction uses the unipotent fundamental domain exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentFundamentalDomainExistsStatement.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentFundamentalDomainExistsStatement.lean#L12-L16

import Mathlib
import Definitions.hex_2d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainExists
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unipotent_fundamental_domain_exists : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' → B.IsGood σ → G.IsGood B → G₁.IsGood B →
    ∀ μN : Measure (unip σ G.V H), μN.IsHaarMeasure →
    ∃ 𝓕 : Set (unip σ G.V H), IsFundamentalDomain ((ratU σ G.V.J).subgroupOf (unip σ G.V H)) 𝓕 μN ∧ μN 𝓕 ≠ 0 ∧ μN 𝓕 ≠ ⊤ := by sorry
