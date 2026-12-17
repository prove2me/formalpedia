-- Prove2me | Theorems.hex_f9.hex_09.Thm_GlobalTheory_LogBasis_exists_basis_of_dual
-- name    : GlobalTheory.LogBasis.exists_basis_of_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:23:17.938593+00:00
-- url     : https://prove2.me/theorems/f909bdc3-4bcf-590d-9c95-260c87568b58
-- title:
--   Log Basis: exists basis of dual
-- statement:
--   The Log Basis construction uses the exists basis of dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLogVectorFieldBasisToroidalModelSnc.lean#L101-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLogVectorFieldBasisToroidalModelSnc.lean#L101-L174

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_9b.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularSequenceExtendCoords
import Definitions.hex_3e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogVectorFieldBasisToroidalModelSnc
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogBasis

theorem GlobalTheory.LogBasis.exists_basis_of_dual {K R : Type} [CommRing R] [IsNoetherianRing R] (hQ : ∀ n : ℕ, IsUnit ((n : R) + 1))
    (φ : K → R) {n m : ℕ} (z : Fin n → R) (d : Fin n → Derivation ℤ R R)
    (hd : ∀ k l, d k (z l) = if k = l then 1 else 0) (h0 : ∀ k a, d k (φ a) = 0)
    (hspan : ∀ D : Derivation ℤ R R, (∀ a, D (φ a) = 0) → D = ∑ k, D (z k) • d k)
    (e : Fin m → Fin n) (he : Function.Injective e) (M : Submodule R (Derivation ℤ R R))
    (hM : ∀ D, D ∈ M ↔ (∀ a, D (φ a) = 0) ∧ ∀ f ∈ Ideal.span {∏ i, z (e i)}, D f ∈ Ideal.span {∏ i, z (e i)}) :
    ∃ b : Module.Basis (Fin n) R M, ∀ i k, (b k).1 (z (e i)) = if k = e i then z (e i) else 0 := by sorry
