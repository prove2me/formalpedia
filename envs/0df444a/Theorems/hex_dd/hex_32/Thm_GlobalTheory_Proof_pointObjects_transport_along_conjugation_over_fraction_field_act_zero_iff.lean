-- Prove2me | Theorems.hex_dd.hex_32.Thm_GlobalTheory_Proof_pointObjects_transport_along_conjugation_over_fraction_field_act_zero_iff
-- name    : GlobalTheory.Proof.pointObjects_transport_along_conjugation_over_fraction_field.act_zero_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:24:20.303158+00:00
-- url     : https://prove2.me/theorems/dd32e2df-6695-5d26-8200-20ced82176c2
-- title:
--   point Objects transport along conjugation over fraction field: act zero iff
-- statement:
--   The point Objects transport along conjugation over fraction field construction uses the act zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PointObjectsTransportAlongConjugationOverFractio.lean#L185-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PointObjectsTransportAlongConjugationOverFractio.lean#L185-L189

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_df.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDeterminant
import Definitions.hex_00.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PointObjectsTransportAlongConjugationOverFractio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.pointObjects_transport_along_conjugation_over_fraction_field
variable {A K : Type} [CommRing A] [CommRing K] {n : ℕ}
variable {f : A →+* K} {P : GL (Fin n) K} {a a' b b' : Matrix (Fin n) (Fin n) A}
variable {r t : ℕ}
variable {e : (Fin n → K) ≃ₗ[K] ((Fin r → K) × (Fin t → K))}

theorem GlobalTheory.Proof.pointObjects_transport_along_conjugation_over_fraction_field.act_zero_iff {d : Fin t → A} : Act f e a 0 d ↔
    ∀ u, e ((a.map f).mulVec u) = (0, fun c => f (d c) * (e u).2 c) := by sorry
