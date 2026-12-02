-- Prove2me | Theorems.hex_f9.hex_de.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_exists_smul_mem_of_mem_span_field_0d187f2f0d68
-- name    : P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_exists_smul_mem_of_mem_span_field_0d187f2f0d68
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:27:11.483474+00:00
-- url     : https://prove2.me/theorems/f9debcb4-ecd5-59e5-ab1a-814e6aca8557
-- title:
--   P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations exists smul mem of mem span field 0d187f2f0d68: P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations
-- statement:
--   The P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations exists smul mem of mem span field 0d187f2f0d68 construction uses the P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations exists smul mem of mem span field 0d187f2f0d68 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLatticeOfLocalisations.lean#L59-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLatticeOfLocalisations.lean#L59-L88

import Mathlib
import Definitions.hex_8c.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_Statements
import Definitions.hex_a0.hex_c8.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_AlgebraMapFMemLocIntegers
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_ad.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLatticeOfLocalisations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LatticeLemmas
open NumberField TensorProduct IsDedekindDomain Submodule
open GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.LatticeLemmas.LatticeOfLocalisations
variable {K : Type*} [Field K] [NumberField K]
variable {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
set_option linter.unusedSectionVars false
variable (v : HeightOneSpectrum (𝓞 K))

theorem P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_exists_smul_mem_of_mem_span_field_0d187f2f0d68
    (P : Submodule (v.adicCompletionIntegers K) (v.adicCompletion K ⊗[K] V))
    {y : v.adicCompletion K ⊗[K] V} (hy : y ∈ span (v.adicCompletion K) (P : Set _)) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ algebraMap K (v.adicCompletion K) (d : K) • y ∈ P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LatticeLemmas».«LatticeOfLocalisations».«exists_smul_mem_of_mem_span_field» := P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_exists_smul_mem_of_mem_span_field_0d187f2f0d68
