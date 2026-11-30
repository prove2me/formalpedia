-- Prove2me | Theorems.hex_f4.hex_c4.Thm_GroundTheory_Automorphic_Anisotropic_conj_eq_conj_iff
-- name    : GroundTheory.Automorphic.Anisotropic.conj_eq_conj_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:42:11.235895+00:00
-- url     : https://prove2.me/theorems/f4c4a0de-3860-5269-9052-bd30045262da
-- title:
--   Anisotropic: conj eq conj iff
-- statement:
--   The Anisotropic construction uses the conj eq conj iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicOrbit.lean#L37-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicOrbit.lean#L37-L52

import Mathlib
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_1a.hex_68.Def_GroundTheory_AutomorphicForms_AnisotropicOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField IsDedekindDomain Topology Set Matrix
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {𝒢 W : Type*} [Group 𝒢]

theorem GroundTheory.Automorphic.Anisotropic.conj_eq_conj_iff {R : Type*} [Ring R] (g g' : Rˣ) (x : R) :
    (g : R) * x * ↑g⁻¹ = g' * x * ↑g'⁻¹ ↔ ((g⁻¹ * g' : Rˣ) : R) * x = x * ((g⁻¹ * g' : Rˣ) : R) := by sorry
