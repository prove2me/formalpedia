-- Prove2me | Theorems.hex_e8.hex_75.Thm_GlobalTheory_TwistDet_IsSub_admissible
-- name    : GlobalTheory.TwistDet.IsSub.admissible
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:42:19.06264+00:00
-- url     : https://prove2.me/theorems/e875e2bc-9026-595d-86ba-daf4688c4aa7
-- title:
--   Is Sub: admissible
-- statement:
--   The Is Sub construction uses the admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSubgroupIsUnit.lean#L249-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSubgroupIsUnit.lean#L249-L266

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Definitions.hex_61.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubgroupIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.AntiRamConj
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
variable {D : Formalism.BasicNotions.D7}
variable {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (Y : NExp D.R D.host D.what₂ D.LL0 N X)

theorem GlobalTheory.TwistDet.IsSub.admissible {ι : Type} {i : X.Tw} {M : ℕ} {A : Finset (PlE D.host)} {P : ι → PlE D.host}
    {d : PlE D.host → (GE N →* Multiplicative (ZMod (X.l i ^ M)))} (hd : IsCoord Y i M d)
    (hA : SlopeTestRemainingChoices X i M A P fun q => d (P q)) (hq : placesOver D.host.E D.host.q ⊆ A)
    (hd' : placesOver D.host.E D.host.d ⊆ A) {J : Finset ι} {Q : Finset (PlE D.host)} (h : IsSub P J Q) :
    QOk X i Q ∧ Formalism.MainNotions.IntegralHeckeForms.ClsQ (D := D) Q ∧ Disjoint Q A ∧
      ∀ v ∈ Q, GoodChar X i M v (d v) ∧ normV v % (2 * X.l i ^ M) = 1 := by sorry
