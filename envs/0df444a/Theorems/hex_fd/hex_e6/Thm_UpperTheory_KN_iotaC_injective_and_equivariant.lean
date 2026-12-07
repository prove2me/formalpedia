-- Prove2me | Theorems.hex_fd.hex_e6.Thm_UpperTheory_KN_iotaC_injective_and_equivariant
-- name    : UpperTheory.KN.iotaC_injective_and_equivariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:48:36.333699+00:00
-- url     : https://prove2.me/theorems/fde67bf3-5f8b-534c-b4fe-fc2cb8ca8b13
-- title:
--   KN: iota C injective and equivariant
-- statement:
--   The KN construction uses the iota C injective and equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/IotaCInjectiveAndEquivariant.lean#L49-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/IotaCInjectiveAndEquivariant.lean#L49-L69

import Mathlib
import Definitions.hex_a9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTwistedCharacterCocycleOfTorsionLocalCocyc
import Definitions.hex_d8.hex_ed.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_IotaCInjectiveAndEquivariant
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.UseLoc.Cases

theorem UpperTheory.KN.iotaC_injective_and_equivariant :
    ∀ {O LL : Type} [CommRing O] [Field LL] [Algebra O LL] (hinj : Function.Injective (algebraMap O LL)) {G : Type} [Group G]
      [TopologicalSpace G] (N : G →* Matrix (Fin 1) (Fin 1) O) (χ ψ : G →* Oˣ) (lam : O) (a : ℕ),
      (∀ g, (((χ g)⁻¹ * ψ g : Oˣ) : O) = N g 0 0) →
      Function.Injective (iotaC LL lam a) ∧ ∀ (g : G) (u : ↥(latOne hinj ψ).T ⊗[O] ↥(Xq LL lam a)),
        iotaC LL lam a (tableLineDegreeTwo.actTw (latOne hinj ψ) ↥(Xq LL lam a) χ g u) = actD (stdLatG hinj N) g (iotaC LL lam a u) := by sorry
