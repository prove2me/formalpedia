-- Prove2me | Theorems.hex_f3.hex_cb.Thm_LateralTheory_EtaleFoundations_FirstChernUniqueness_res_zero_neg
-- name    : LateralTheory.EtaleFoundations.FirstChernUniqueness.res_zero_neg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:30:13.131153+00:00
-- url     : https://prove2.me/theorems/f3cb6bab-90f6-5a9a-8622-445694961762
-- title:
--   First Chern Uniqueness: res zero neg
-- statement:
--   The First Chern Uniqueness construction uses the res zero neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyExistsQthRootOfUnitWhenQInvertible.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyExistsQthRootOfUnitWhenQInvertible.lean#L13-L15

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

theorem LateralTheory.EtaleFoundations.FirstChernUniqueness.res_zero_neg (q : ℕ) (s : ℤ) (hs : s < 0) : IsZero ((res _ (tw q 1)).X s) := by sorry
