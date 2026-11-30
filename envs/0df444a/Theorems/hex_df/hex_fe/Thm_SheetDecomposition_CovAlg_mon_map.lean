-- Prove2me | Theorems.hex_df.hex_fe.Thm_SheetDecomposition_CovAlg_mon_map
-- name    : SheetDecomposition.CovAlg.mon_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:02:25.197559+00:00
-- url     : https://prove2.me/theorems/dffe512e-71da-500d-8e34-bbcea47138b9
-- title:
--   Cov Alg: mon map
-- statement:
--   The Cov Alg construction uses the mon map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/CoverRootsAlg.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/CoverRootsAlg.lean#L13-L15

import Mathlib
import Definitions.hex_c9.hex_60.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.CovAlg
open Polynomial

theorem SheetDecomposition.CovAlg.mon_map {R S : Type} [CommRing R] [CommRing S] {d : ℕ} (a : Fin d → R) (f : R →+* S) :
    (mon a).map f = mon fun j => f (a j) := by sorry
