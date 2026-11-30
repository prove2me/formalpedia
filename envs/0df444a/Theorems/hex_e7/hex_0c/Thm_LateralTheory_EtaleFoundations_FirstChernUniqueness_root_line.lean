-- Prove2me | Theorems.hex_e7.hex_0c.Thm_LateralTheory_EtaleFoundations_FirstChernUniqueness_root_line
-- name    : LateralTheory.EtaleFoundations.FirstChernUniqueness.root_line
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:30:17.621565+00:00
-- url     : https://prove2.me/theorems/e70c4cf8-cd6c-5956-8fc6-6164881a7a21
-- title:
--   First Chern Uniqueness: root line
-- statement:
--   The First Chern Uniqueness construction uses the root line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyExistsQthRootOfUnitWhenQInvertible.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyExistsQthRootOfUnitWhenQInvertible.lean#L49-L53

import Definitions.hex_7b.hex_f4.Def_Development_EtaleCohomology_TateTwists_FirstChernSpecOfRepresentative
import Definitions.hex_2f.hex_25.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsQthRootOfUnitWhenQInvertible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.FirstChernUniqueness

theorem LateralTheory.EtaleFoundations.FirstChernUniqueness.root_line (hr : EtaleLocallyExistsQthRootOfUnitWhenQInvertible) (q : ℕ) [NeZero q] {E : Spc} (L : E ⟶ ofCat (glCat 1)) (hi : Inv q E)
    (U : Scheme.{0}) (x : Sx E 1 U) : Loc U fun V g => ∃ v : (Γ(V, ⊤))ˣ, v ^ q = lineUnit L (x.res g) := by sorry
