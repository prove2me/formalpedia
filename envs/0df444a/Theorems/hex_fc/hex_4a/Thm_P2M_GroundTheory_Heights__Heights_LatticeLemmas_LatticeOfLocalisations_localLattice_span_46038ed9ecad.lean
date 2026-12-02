-- Prove2me | Theorems.hex_fc.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_localLattice_span_46038ed9ecad
-- name    : P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_localLattice_span_46038ed9ecad
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:27:29.219826+00:00
-- url     : https://prove2.me/theorems/fc4a5cbc-620e-5507-891d-743ee1a50c66
-- title:
--   P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations local Lattice span 46038ed9ecad: P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations local Lattice s
-- statement:
--   The P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations local Lattice span 46038ed9ecad construction uses the P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations local Lattice span 46038ed9ecad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLatticeOfLocalisations.lean#L111-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLatticeOfLocalisations.lean#L111-L119

import Mathlib
import Definitions.hex_8c.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_Statements
import Definitions.hex_a0.hex_c8.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_AlgebraMapFMemLocIntegers
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_ad.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLatticeOfLocalisations
import Theorems.hex_4c.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_localLattice_span_d9c3f7370b5e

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

theorem P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_localLattice_span_46038ed9ecad (s : Set V) :
    localLattice v (span (𝓞 K) s) = span (v.adicCompletionIntegers K) (toLocal v '' s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LatticeLemmas».«LatticeOfLocalisations».«localLattice_span» := P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_localLattice_span_46038ed9ecad
