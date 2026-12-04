-- Prove2me | Theorems.hex_fc.hex_a0.Thm_GlobalTheory_Katz_WDer_coboundaryOne_teichmullerLift_mem_integralDifferential
-- name    : GlobalTheory.Katz.WDer.coboundaryOne_teichmullerLift_mem_integralDifferential
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:10:33.234486+00:00
-- url     : https://prove2.me/theorems/fca05c1d-6a8b-5bb8-896a-b41345ea712b
-- title:
--   WDer: coboundary One teichmuller Lift mem integral Differential
-- statement:
--   The WDer construction uses the coboundary One teichmuller Lift mem integral Differential property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreePartIntegralDifferentialOfCoboundary.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreePartIntegralDifferentialOfCoboundary.lean#L29-L40

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneousStatement
import Definitions.hex_07.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryEqAdditiveLeadingTermsStatement
import Definitions.hex_24.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawLinearCoeffAdditiveStatement
import Definitions.hex_c5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstMemIntegralDifferentialSubmoduleStatement
import Definitions.hex_87.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreePartIntegralDifferentialOfCoboundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Katz GlobalTheory.Katz.WDer

theorem GlobalTheory.Katz.WDer.coboundaryOne_teichmullerLift_mem_integralDifferential (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [PerfectRing k p] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k) (hμ : IsLaw μ)
    (g : MvPowerSeries (Fin d) (Fr p k)) (hg : g ∈ quasiInt p k (Fin d)) :
    cob1 (fun i => lift p (μ i)) g ∈ quasiInt p k (Fin d ⊕ Fin d) := by sorry
