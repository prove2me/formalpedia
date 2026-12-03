-- Prove2me | Theorems.hex_db.hex_82.Thm_P2M_Formalism_BasicNotions_Examples__inverseEmbeddingProduct_stabilizer_det_bc7e7af3e2ff
-- name    : P2M_Formalism_BasicNotions_Examples__inverseEmbeddingProduct_stabilizer_det_bc7e7af3e2ff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T07:01:54.367767+00:00
-- url     : https://prove2.me/theorems/db82b51a-7b93-5bd6-979c-9dc73e550031
-- title:
--   P2 M Formalism Basic Notions Examples  inverse Embedding Product stabilizer det bc7e7af3e2ff: P2 M Formalism Basic Notions Examples  inverse Embedding Product stabilizer det bc7e7af3e2ff
-- statement:
--   The P2 M Formalism Basic Notions Examples  inverse Embedding Product stabilizer det bc7e7af3e2ff construction uses the P2 M Formalism Basic Notions Examples  inverse Embedding Product stabilizer det bc7e7af3e2ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RelDet.lean#L94-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RelDet.lean#L94-L106

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_93.hex_57.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RelDetCore
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_0a.hex_3b.Def_Development_AutomorphicArithmetic_WeightCongruences_IsRootOfIntegral
import Definitions.hex_f4.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RelDet
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {Tau : Type} [Fintype Tau] (emb : Tau → (E →+* ℂ))

theorem P2M_Formalism_BasicNotions_Examples__inverseEmbeddingProduct_stabilizer_det_bc7e7af3e2ff (hstar : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = starRingEnd ℂ (φ x))
    (hmu : ∀ x : E, (∃ m : ℕ, 0 < m ∧ x ^ m = 1) → ∏ τ : Tau, emb τ x = 1)
    {N : ℕ} (δ : Matrix.unitaryGroup (Fin N) E) (L : SDLat E N)
    (hδ : SDLat.smulLat (δ : Matrix (Fin N) (Fin N) E) L.1 = L.1) : inverseEmbeddingProduct emb (detU δ) = 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«inverseEmbeddingProduct_stabilizer_det» := P2M_Formalism_BasicNotions_Examples__inverseEmbeddingProduct_stabilizer_det_bc7e7af3e2ff
