-- Prove2me | Theorems.hex_fa.hex_db.Thm_P2M_GroundTheory_Global_infiniteAdelicChar_apply__5e4b54b2c0db
-- name    : P2M_GroundTheory_Global_infiniteAdelicChar_apply__5e4b54b2c0db
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:32.630052+00:00
-- url     : https://prove2.me/theorems/fadbe7c6-267c-5b72-b4fb-3c2c08d48724
-- title:
--   P2 M Ground Theory Global infinite Adelic Char apply  5e4b54b2c0db: P2 M Ground Theory Global infinite Adelic Char apply  5e4b54b2c0db
-- statement:
--   The P2 M Ground Theory Global infinite Adelic Char apply  5e4b54b2c0db construction uses the P2 M Ground Theory Global infinite Adelic Char apply  5e4b54b2c0db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L130-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L130-L131

import Mathlib
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem P2M_GroundTheory_Global_infiniteAdelicChar_apply__5e4b54b2c0db (w : InfinitePlace K) (z : w.Completion) :
    infiniteAdelicChar K w z = adelicChar K (infinitePlaceIncl w z) := by sorry

alias «GroundTheory».«Global».«infiniteAdelicChar_apply'» := P2M_GroundTheory_Global_infiniteAdelicChar_apply__5e4b54b2c0db
