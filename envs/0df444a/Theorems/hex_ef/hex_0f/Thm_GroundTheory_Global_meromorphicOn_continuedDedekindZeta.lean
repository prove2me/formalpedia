-- Prove2me | Theorems.hex_ef.hex_0f.Thm_GroundTheory_Global_meromorphicOn_continuedDedekindZeta
-- name    : GroundTheory.Global.meromorphicOn_continuedDedekindZeta
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:29:07.784594+00:00
-- url     : https://prove2.me/theorems/ef0ff66c-d92f-5037-b40e-5c963c93a2fe
-- title:
--   Global: meromorphic On continued Dedekind Zeta
-- statement:
--   The Global construction uses the meromorphic On continued Dedekind Zeta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindZetaContinuation.lean#L93-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindZetaContinuation.lean#L93-L107

import Mathlib
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped Real
open GroundTheory GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
open HeckeCharacter

theorem GroundTheory.Global.meromorphicOn_continuedDedekindZeta : MeromorphicOn (continuedDedekindZeta K) univ := by sorry
