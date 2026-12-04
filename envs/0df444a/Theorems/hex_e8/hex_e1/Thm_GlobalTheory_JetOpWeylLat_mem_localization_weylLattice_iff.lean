-- Prove2me | Theorems.hex_e8.hex_e1.Thm_GlobalTheory_JetOpWeylLat_mem_localization_weylLattice_iff
-- name    : GlobalTheory.JetOpWeylLat.mem_localization_weylLattice_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:10:22.179492+00:00
-- url     : https://prove2.me/theorems/e8e15bcf-81c8-566b-a494-16113b6777f7
-- title:
--   Jet Op Weyl Lat: mem localization weyl Lattice iff
-- statement:
--   The Jet Op Weyl Lat construction uses the mem localization weyl Lattice iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmulMemLocPOfVal.lean#L122-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmulMemLocPOfVal.lean#L122-L133

import Mathlib
import Definitions.hex_76.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeFactsAt
import Definitions.hex_ca.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHomogeneousOfMemWeyl
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulMemLocPOfVal
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint
noncomputable section
open GlobalTheory GlobalTheory.JetOpWeylLat
open GlobalTheory.JetPoint GlobalTheory.LiftTypePrime Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {a b : ℕ}

theorem GlobalTheory.JetOpWeylLat.mem_localization_weylLattice_iff (w : HeightOneSpectrum (𝓞 K)) (lam : ι → DomWeight a)
    {M : ι → Submodule (𝓞 K) (Fin a → K)} (hM : LatWithBasis w M 1) (F : Formalism.L2.DIV.VV K lam) :
    F ∈ localization₂ w.asIdeal (delK lam fun τ => dualFr (M τ)) ↔ (F : Pol K ι a) ∈ localization₂ w.asIdeal (delStd K lam) := by sorry
