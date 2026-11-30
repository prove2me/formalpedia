-- Prove2me | Theorems.hex_e2.hex_da.Thm_GlobalTheory_CompanionTheory_LocHom_map_away_smul
-- name    : GlobalTheory.CompanionTheory.LocHom.map_away_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:01:00.815406+00:00
-- url     : https://prove2.me/theorems/e2da515c-2485-4db0-b6fc-b0b826e3a5a1
-- title:
--   Loc Hom: map away smul
-- statement:
--   The Loc Hom construction uses the map away smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalizedModuleBaseChange.lean#L42-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalizedModuleBaseChange.lean#L42-L60

import Mathlib
import Definitions.hex_4e.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizedModuleBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocHom
variable {R : Type*} [CommRing R]

theorem GlobalTheory.CompanionTheory.LocHom.map_away_smul {f : R} {P D : Type*} [AddCommGroup P] [Module R P]
    [Module (Localization.Away f) P] [IsScalarTower R (Localization.Away f) P]
    [CommRing D] [Algebra R D] (ρ : Localization.Away f →ₐ[R] D) (φ : P →ₗ[R] D)
    (a : Localization.Away f) (p : P) : φ (a • p) = ρ a * φ p := by sorry
