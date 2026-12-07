-- Prove2me | Theorems.hex_f1.hex_bc.Thm_GlobalTheory_LTTateC_mem_torsion_of_hasSum
-- name    : GlobalTheory.LTTateC.mem_torsion_of_hasSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:51:08.751813+00:00
-- url     : https://prove2.me/theorems/f1bcc958-f3d5-558f-833f-69798407b727
-- title:
--   LTTate C: mem torsion of has Sum
-- statement:
--   The LTTate C construction uses the mem torsion of has Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfHasSumZero.lean#L132-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfHasSumZero.lean#L132-L144

import Mathlib
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_cf.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateAction
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ExistsNotInduces
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfHasSumZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LTTateC
open ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
  {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {M : Type} [Field M] [ValuativeRel M] [TopologicalSpace M] [IsValuativeTopology M]
  [Algebra K M] [ValuativeExtension K M] [Algebra.IsAlgebraic K M]

theorem GlobalTheory.LTTateC.mem_torsion_of_hasSum (θ : M →+* ℂ_[l]) (hθ : Continuous θ) {π : 𝒪[K]} (hπ : Irreducible π)
    {f : PowerSeries 𝒪[K]} (hf : IsLubinTateSeries π f) (x : ℕ → IdealPoint M (lubinTateFormalGroup hπ hf))
    (hS : ∀ n, HasSum (fun i => θ (algebraMap K M ((PowerSeries.coeff i f : 𝒪[K]) : K)) * θ (x (n + 1)).val ^ i)
      (θ (x n).val)) (h0 : x 0 = 0) (n : ℕ) : x n ∈ lubinTateTorsion M (hπ := hπ) hf n := by sorry
