-- Prove2me | Theorems.hex_fd.hex_a8.Thm_Formalism_MainNotions_DIV_Inh_nuQ_anti
-- name    : Formalism.MainNotions.DIV.Inh.nuQ_anti
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:22:41.32813+00:00
-- url     : https://prove2.me/theorems/fda8f382-64db-4676-b93c-0e7cfe8d29c2
-- title:
--   Inh: nu Q anti
-- statement:
--   The Inh construction uses the nu Q anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L224-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L224-L228

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau)

theorem Formalism.MainNotions.DIV.Inh.nuQ_anti (i : ℕ) (hi : i < D.R.m) (r s : ℕ) (hrs : r ≤ s) (hs : s < D.R.N i) :
    nuQ D u τ i s ≤ nuQ D u τ i r := by sorry
