-- Prove2me | Theorems.hex_ee.hex_6b.Thm_GlobalTheory_WeilM_summable_norm_of_mem_schA
-- name    : GlobalTheory.WeilM.summable_norm_of_mem_schA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:21:47.21722+00:00
-- url     : https://prove2.me/theorems/ee6bc7f5-288f-4ac7-9cd5-826ae276d74e
-- title:
--   Weil M: summable norm of mem sch A
-- statement:
--   The Weil M construction uses the summable norm of mem sch A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNatMulIntegralOfIsCompact.lean#L198-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNatMulIntegralOfIsCompact.lean#L198-L201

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

theorem GlobalTheory.WeilM.summable_norm_of_mem_schA {κ : Type} [Fintype κ]
    {Φ : (κ → AdeleRing (𝓞 F) F) → ℂ} (hΦ : Φ ∈ _root_.GlobalTheory.WeilM.schA F κ) :
    Summable fun ξ : κ → F => ‖Φ (fun i => algebraMap F (AdeleRing (𝓞 F) F) (ξ i))‖ := by sorry
