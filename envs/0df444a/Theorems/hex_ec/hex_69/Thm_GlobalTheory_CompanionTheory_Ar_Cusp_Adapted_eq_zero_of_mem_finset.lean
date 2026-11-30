-- Prove2me | Theorems.hex_ec.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Adapted_eq_zero_of_mem_finset
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Adapted.eq_zero_of_mem_finset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:36:36.403672+00:00
-- url     : https://prove2.me/theorems/ec69c075-baf7-5855-8614-628973da40d4
-- title:
--   Adapted: eq zero of mem finset
-- statement:
--   The Adapted construction uses the eq zero of mem finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AdaptedGramDetPositive.lean#L28-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AdaptedGramDetPositive.lean#L28-L63

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_c9.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramDetNeZeroOfIndep
import Definitions.hex_dd.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdaptedGramDetPositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Adapted
variable {k V O : Type} [Field k] [AddCommGroup V] [Module k V] [CommRing O]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Adapted.eq_zero_of_mem_finset (ρ : O →+* Module.End k V) (σ : O →+* k)
    (t : Finset {τ : O →+* k // τ ≠ σ}) :
    ∀ x ∈ eigSp ρ σ, x ∈ (⨆ i ∈ t, eigSp ρ i.1) → x = 0 := by sorry
