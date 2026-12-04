-- Prove2me | Theorems.hex_dc.hex_58.Thm_P2M_GlobalTheory_HWL_IoLayer_comm___883c3623f9fd
-- name    : P2M_GlobalTheory_HWL_IoLayer_comm___883c3623f9fd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:57:22.226263+00:00
-- url     : https://prove2.me/theorems/dc58bd01-8a42-514a-9218-8274c64d04d8
-- title:
--   P2 M Global Theory HWL Io Layer comm   883c3623f9fd: P2 M Global Theory HWL Io Layer comm   883c3623f9fd
-- statement:
--   The P2 M Global Theory HWL Io Layer comm   883c3623f9fd construction uses the P2 M Global Theory HWL Io Layer comm   883c3623f9fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqTeichmullerOfFrobenius.lean#L519-L530
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqTeichmullerOfFrobenius.lean#L519-L530

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffTeichSub
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLawsStatement
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_c8.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTeichmullerOfFrobenius
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.IoLayer
variable {O S : Type} [CommRing O] [CommRing S] [Algebra O S] {n : ℕ}

theorem P2M_GlobalTheory_HWL_IoLayer_comm___883c3623f9fd (p : ℕ) (φ₀ : O⟦X⟧ →ₐ[O] O⟦X⟧) (h0 : φ₀ X = (1 + X) ^ p - 1) (f : LetA O n →ₐ[O] S)
    (u : (ZMod n → O) →ₐ[O] S) (hu : ∀ o, f (cst O n o) = u o) (φ : S →ₐ[O] S) (t : S)
    (ht : f letπ = t - 1) (hφ : φ t = t ^ p) (hc : u.comp (shift O n) = φ.comp u)
    (hs : ∀ x : S, (∀ k, (t ^ p - 1) ^ k ∣ x) → x = 0) : f.comp (letφ φ₀) = φ.comp f := by sorry

alias «GlobalTheory».«HWL».«IoLayer».«comm_φ» := P2M_GlobalTheory_HWL_IoLayer_comm___883c3623f9fd
