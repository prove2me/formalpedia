-- Prove2me | Theorems.hex_ea.hex_69.Thm_GlobalTheory_GaugeTransport_mem_of_mem_span
-- name    : GlobalTheory.GaugeTransport.mem_of_mem_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:59:39.561701+00:00
-- url     : https://prove2.me/theorems/ea6931cf-94cf-5f86-b300-414540143c36
-- title:
--   Gauge Transport: mem of mem span
-- statement:
--   The Gauge Transport construction uses the mem of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaugeVolumeEqOfSemilinearIsometryGenus.lean#L369-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaugeVolumeEqOfSemilinearIsometryGenus.lean#L369-L380

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_11.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MuGPreimageConj
import Definitions.hex_4a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClosedEmbeddingOfCongruenceSubgroupsConj
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_f2.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeVolumeEqOfSemilinearIsometryGenus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeTransport
open Formalism.UG

theorem GlobalTheory.GaugeTransport.mem_of_mem_span {R R' : Type} [CommRing R] [CommRing R'] {n m : ℕ} {S : Subring R} {S' : Subring R'}
    (X : Set (Fin m → R')) (L : Submodule S (Fin n → R)) (Ψ : (Fin m → R') →+ (Fin n → R)) (ρ : R' → R)
    (hρ : ∀ s ∈ S', ρ s ∈ S) (hΨ : ∀ r w, Ψ (r • w) = ρ r • Ψ w) (hX : ∀ x ∈ X, Ψ x ∈ L) :
    ∀ w ∈ Submodule.span S' X, Ψ w ∈ L := by sorry
