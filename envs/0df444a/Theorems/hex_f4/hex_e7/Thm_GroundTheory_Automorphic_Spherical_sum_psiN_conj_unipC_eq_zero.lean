-- Prove2me | Theorems.hex_f4.hex_e7.Thm_GroundTheory_Automorphic_Spherical_sum_psiN_conj_unipC_eq_zero
-- name    : GroundTheory.Automorphic.Spherical.sum_psiN_conj_unipC_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:47:10.994987+00:00
-- url     : https://prove2.me/theorems/f4e702b3-f65c-539e-85cf-1283a4f9052c
-- title:
--   Spherical: sum psi N conj unip C eq zero
-- statement:
--   The Spherical construction uses the sum psi N conj unip C eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldWhittaker.lean#L218-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldWhittaker.lean#L218-L236

import Mathlib
import Definitions.hex_7f.hex_1d.Def_GroundTheory_AutomorphicForms_MacdonaldFormula
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue''

theorem GroundTheory.Automorphic.Spherical.sum_psiN_conj_unipC_eq_zero {ψ₀ : AddChar F ℂ} (hψ₀ : ∀ x ∈ 𝒪[F], ψ₀ x = 1)
    (hψ₁ : ∃ x : F, π * x ∈ 𝒪[F] ∧ ψ₀ x ≠ 1) {l : Fin n → ℤ} {S : Finset (Fin n)} {i j : Fin n}
    (hij : (j : ℕ) = i + 1) (hi : i ∈ S) (hj : j ∉ S) (hl : l j = l i + 1) :
    ∑ c : Pairs S → 𝓀[F], Whittaker.psiN ψ₀ (torusPow F n l * unipC S c * torusPow F n (-l)) = 0 := by sorry
