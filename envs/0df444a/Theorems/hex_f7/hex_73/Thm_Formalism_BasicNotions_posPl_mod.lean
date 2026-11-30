-- Prove2me | Theorems.hex_f7.hex_73.Thm_Formalism_BasicNotions_posPl_mod
-- name    : Formalism.BasicNotions.posPl_mod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:32:50.346109+00:00
-- url     : https://prove2.me/theorems/f77359be-c262-4ddf-86d9-3e7ff7e3f42e
-- title:
--   Basic Notions: pos Pl mod
-- statement:
--   The Basic Notions construction uses the pos Pl mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L75-L76

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.FrobeniusOrbits Formalism.MainNotions.G
open scoped BigOperators

theorem Formalism.BasicNotions.posPl_mod (D : D7) (p : ℕ) (z : Bool × HH D) (e : ℕ) : posPl D p z (e % nP D p) = posPl D p z e := by sorry
