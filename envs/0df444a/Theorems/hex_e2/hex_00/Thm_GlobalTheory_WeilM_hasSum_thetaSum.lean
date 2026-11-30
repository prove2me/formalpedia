-- Prove2me | Theorems.hex_e2.hex_00.Thm_GlobalTheory_WeilM_hasSum_thetaSum
-- name    : GlobalTheory.WeilM.hasSum_thetaSum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:35:19.743131+00:00
-- url     : https://prove2.me/theorems/e200b205-9104-467c-9b5a-a66935dfcef9
-- title:
--   Weil M: has Sum theta Sum
-- statement:
--   The Weil M construction uses the has Sum theta Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNatMulIntegralOfIsCompact.lean#L206-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNatMulIntegralOfIsCompact.lean#L206-L211

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
open GlobalTheory GlobalTheory.WeilM
variable (F : Type) [Field F] [NumberField F]
open NumberField IsDedekindDomain
open scoped Classical
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.WeilM.hasSum_thetaSum {κ : Type} [Fintype κ]
    {Φ : (κ → AdeleRing (𝓞 F) F) → ℂ} (hΦ : Φ ∈ _root_.GlobalTheory.WeilM.schA F κ) :
    HasSum (fun ξ : κ → F => Φ (fun i => algebraMap F (AdeleRing (𝓞 F) F) (ξ i)))
      (_root_.GlobalTheory.WeilM.thetaSum F Φ) := by sorry
