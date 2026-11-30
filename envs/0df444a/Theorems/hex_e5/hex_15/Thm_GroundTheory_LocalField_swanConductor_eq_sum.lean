-- Prove2me | Theorems.hex_e5.hex_15.Thm_GroundTheory_LocalField_swanConductor_eq_sum
-- name    : GroundTheory.LocalField.swanConductor_eq_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:47:53.713493+00:00
-- url     : https://prove2.me/theorems/e5154a41-2249-5f7e-a0e6-da4cdbb9ed02
-- title:
--   Local Field: swan Conductor eq sum
-- statement:
--   The Local Field construction uses the swan Conductor eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L293-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L293-L311

import Mathlib
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
omit [FiniteDimensional ℂ V]

theorem GroundTheory.LocalField.swanConductor_eq_sum (ρ : Representation ℂ (L ≃ₐ[K] L) V) {N : ℕ}
    (hN : lowerRamificationGroup K L N = ⊥) :
    swanConductor ρ = ∑ i ∈ Finset.range N,
      (Nat.card (lowerRamificationGroup K L ((i + 1 : ℕ) : ℤ)) /
          Nat.card (lowerRamificationGroup K L 0) : ℚ) *
        ((finrank ℂ V -
          finrank ℂ (invariants (ρ.comp (lowerRamificationGroup K L ((i + 1 : ℕ) : ℤ)).subtype)) : ℕ)
            : ℚ) := by sorry
