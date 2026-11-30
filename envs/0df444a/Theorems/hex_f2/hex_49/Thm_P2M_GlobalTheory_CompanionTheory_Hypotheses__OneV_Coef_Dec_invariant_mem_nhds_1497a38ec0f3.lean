-- Prove2me | Theorems.hex_f2.hex_49.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Dec_invariant_mem_nhds_1497a38ec0f3
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Dec_invariant_mem_nhds_1497a38ec0f3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:45:35.621505+00:00
-- url     : https://prove2.me/theorems/f24970e0-13ff-587a-a2e5-a4e137dd965a
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Dec invariant mem nhds 1497a38ec0f3: P2 M Global Theory Companion Theory Hypotheses  One V Coef Dec invariant mem nhds 1497a38ec0f3
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Dec invariant mem nhds 1497a38ec0f3 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Dec invariant mem nhds 1497a38ec0f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SchwartzBruhatEqSumPure.lean#L19-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SchwartzBruhatEqSumPure.lean#L19-L43

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_f6.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_AdmCpt
import Definitions.hex_a2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SchwartzBruhatEqSumPure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Dec
open PI.VolStabS.PositiveNearLattice PI.VolStabS.AdmissibleCompactSupport
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Dec_invariant_mem_nhds_1497a38ec0f3 {f : V → ℂ} (h1 : IsLocallyConstant f) (h2 : HasCompactSupport f) :
    {u : V | ∀ x, f (x + u) = f x} ∈ 𝓝 (0 : V) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Dec».«invariant_mem_nhds» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Dec_invariant_mem_nhds_1497a38ec0f3
