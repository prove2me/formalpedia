-- Prove2me | Theorems.hex_ed.hex_f8.Thm_P2M_GlobalTheory_T_exists_fundamentalDomain_snd_of_two_smul_mem__1d25ee4a921f
-- name    : P2M_GlobalTheory_T_exists_fundamentalDomain_snd_of_two_smul_mem__1d25ee4a921f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:08.666388+00:00
-- url     : https://prove2.me/theorems/edf8f852-7b45-5b7a-81c2-6db520f801fa
-- title:
--   P2 M Global Theory T exists fundamental Domain snd of two smul mem  1d25ee4a921f: P2 M Global Theory T exists fundamental Domain snd of two smul mem  1d25ee4a921f
-- statement:
--   The P2 M Global Theory T exists fundamental Domain snd of two smul mem  1d25ee4a921f construction uses the P2 M Global Theory T exists fundamental Domain snd of two smul mem  1d25ee4a921f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFundamentalDomainSndOfTwoSmulMemStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFundamentalDomainSndOfTwoSmulMemStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFundamentalDomainSndOfTwoSmulMem
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_8b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFundamentalDomainSndOfTwoSmulMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.SkewVol
open scoped TensorProduct ENNReal nonZeroDivisors Classical
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_fundamentalDomain_snd_of_two_smul_mem__1d25ee4a921f : ∀ {ι : Type} [Fintype ι] (Λ : Submodule ℤ ((ι → ℝ) × (ι → ℝ))) [DiscreteTopology Λ], Submodule.span ℝ (Λ : Set ((ι → ℝ) × (ι → ℝ))) = ⊤ → (∀ a b, (a, b) ∈ Λ → ((0 : ι → ℝ), (2 : ℝ) • b) ∈ Λ) → ∃ D : Set (ι → ℝ), MeasurableSet D ∧ ∀ y, ∃! l, l ∈ {b : ι → ℝ | ∃ a, (a, b) ∈ Λ} ∧ y + l ∈ D := by sorry

alias «GlobalTheory».«T».«exists_fundamentalDomain_snd_of_two_smul_mem'» := P2M_GlobalTheory_T_exists_fundamentalDomain_snd_of_two_smul_mem__1d25ee4a921f
