-- Prove2me | Theorems.hex_e5.hex_39.Thm_GlobalTheory_PcrisTwist_le_iSup_eig
-- name    : GlobalTheory.PcrisTwist.le_iSup_eig
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:23:17.856345+00:00
-- url     : https://prove2.me/theorems/e5392157-8c52-5a84-a7d6-7e8d743f43ff
-- title:
--   Pcris Twist: le i Sup eig
-- statement:
--   The Pcris Twist construction uses the le i Sup eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateTwistMultiplicationIntertwines.lean#L41-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateTwistMultiplicationIntertwines.lean#L41-L80

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Definitions.hex_5f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgClosureTensorBcrisToBdRInjective
import Definitions.hex_23.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisRegularOfTensorInj
import Definitions.hex_27.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateTwistMultiplicationIntertwines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct GlobalTheory.Pass GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation GlobalTheory.FontCmp
open GlobalTheory.RegularRing
open GlobalTheory GlobalTheory.PcrisTwist
variable {I LL : Type} [Group I] [Field LL]

theorem GlobalTheory.PcrisTwist.le_iSup_eig {M N J : Type} [AddCommGroup M] [Module LL M] [AddCommGroup N] [Module LL N]
    (S : Finset (I →* LLˣ)) (T : I → M →ₗ[LL] M) (D : Submodule LL M) (hD : ∀ g, ∀ x ∈ D, T g x ∈ D)
    (f : J → M →ₗ[LL] N) (T' : J → I → N →ₗ[LL] N) (hf : ∀ j g x, f j (T g x) = T' j g (f j x))
    (hS : ∀ j, ∀ x ∈ D, f j x ∈ ⨆ b ∈ S, eig (T' j) b) (hsep : ∀ x, (∀ j, f j x = 0) → x = 0) :
    D ≤ ⨆ b ∈ S, D ⊓ eig T b := by sorry
