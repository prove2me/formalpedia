-- Prove2me | Theorems.hex_fb.hex_24.Thm_GlobalTheory_T_card_H0_level_rep_eq
-- name    : GlobalTheory.T.card_H0_level_rep_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:40:26.857244+00:00
-- url     : https://prove2.me/theorems/fb24b9f3-2219-4764-a067-b0ab3d99c706
-- title:
--   T: card H0 level rep eq
-- statement:
--   The T construction uses the card H0 level rep eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardH0LevelRepEqStatement.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardH0LevelRepEqStatement.lean#L10-L14

import Mathlib
import Definitions.hex_48.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH0LevelRepEq
import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_44.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH0LevelRepEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_H0_level_rep_eq : ∀ {O : Type} [CommRing O] {G : Type} [Group G] [TopologicalSpace G] {M : Type} [AddCommGroup M]
    [Module O M] (ρ : Representation O G M) (c : O), Finite ρ.invariants →
    Nat.card (ReciprocityTheory.Gal.H0 (GlobalTheory.ShapeNeg.levRep ρ c)) =
      Nat.card (ρ.invariants ⧸ LinearMap.range (c • LinearMap.id : ρ.invariants →ₗ[O] ρ.invariants)) := by sorry
