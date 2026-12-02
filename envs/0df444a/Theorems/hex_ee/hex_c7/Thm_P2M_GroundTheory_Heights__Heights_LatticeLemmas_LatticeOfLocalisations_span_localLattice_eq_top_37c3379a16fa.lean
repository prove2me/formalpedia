-- Prove2me | Theorems.hex_ee.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_span_localLattice_eq_top_37c3379a16fa
-- name    : P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_span_localLattice_eq_top_37c3379a16fa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T15:26:21.769675+00:00
-- url     : https://prove2.me/theorems/eec74b64-89e1-559e-a9aa-a0fab3cbb029
-- title:
--   P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations span local Lattice eq top 37c3379a16fa: P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations span loc
-- statement:
--   The P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations span local Lattice eq top 37c3379a16fa construction uses the P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations span local Lattice eq top 37c3379a16fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLatticeOfLocalisations.lean#L121-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLatticeOfLocalisations.lean#L121-L138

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

theorem P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_span_localLattice_eq_top_37c3379a16fa (L : Submodule (𝓞 K) V) (hL : span K (L : Set V) = ⊤) :
    span (v.adicCompletion K) (localLattice v L : Set (v.adicCompletion K ⊗[K] V)) = ⊤ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LatticeLemmas».«LatticeOfLocalisations».«span_localLattice_eq_top» := P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_span_localLattice_eq_top_37c3379a16fa
