-- Prove2me | Theorems.hex_e2.hex_5e.Thm_GlobalTheory_TransportHeisF_memS_of_UG
-- name    : GlobalTheory.TransportHeisF.memS_of_UG
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T18:21:09.869975+00:00
-- url     : https://prove2.me/theorems/e25e6f4d-1c4b-58f0-968f-98e9a014c4d8
-- title:
--   Transport Heis F: mem S of UG
-- statement:
--   The Transport Heis F construction uses the mem S of UG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportedWeilDatumCMPreservesSchwartzHeisenber.lean#L198-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportedWeilDatumCMPreservesSchwartzHeisenber.lean#L198-L220

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_d3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzDeterminedBySchrodingerThetaValues
import Definitions.hex_43.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPairOfTransposedGramInverseGram
import Definitions.hex_a7.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalDarbouxQuasiInvariantCmStatement
import Definitions.hex_85.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformHasLevelCmExtensionStatement
import Definitions.hex_87.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousThetaTransformRationalDarbouxCmStatement
import Definitions.hex_25.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffThetaTransformRealLinesCmExtensionStatement
import Definitions.hex_75.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumCMPreservesSchwartzHeisenber
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.TransportHeisF
open Formalism.IndefR.DatumF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
set_option maxHeartbeats 1000000

theorem GlobalTheory.TransportHeisF.memS_of_UG (σ : E →ₐ[F] E) {nS : ℕ} (JS JB : Matrix (Fin nS) (Fin nS) E) (hdet : JS.det ≠ 0) (ξ₀ : E)
    (hξ₀ : ξ₀ ≠ 0) (ξ : AF F ⊗[F] E) (hB : ξ • incM F JB = incM F (ξ₀ • JS⁻¹)) (b : UG (cA σ) (incM F JB)) :
    ∃ G : GL (Fin nS) (AF F ⊗[F] E), G.1 = (b⁻¹).1.1ᵀ ∧ G ∈ HR (AF F) σ JS := by sorry
