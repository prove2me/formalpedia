-- Prove2me | Theorems.hex_f3.hex_30.Thm_P2M_period_ring_base_base_ainf___503719aa8bf5
-- name    : P2M_period_ring_base_base_ainf___503719aa8bf5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:17:37.763502+00:00
-- url     : https://prove2.me/theorems/f33089b1-8223-5991-a1ec-1232ace7592e
-- title:
--   P2 M period ring base base ainf   503719aa8bf5: P2 M period ring base base ainf   503719aa8bf5
-- statement:
--   The P2 M period ring base base ainf   503719aa8bf5 construction uses the P2 M period ring base base ainf   503719aa8bf5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/AinfPlusInjectivity/BaseAinfPlus.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/AinfPlusInjectivity/BaseAinfPlus.lean#L13-L14

import Definitions.hex_6d.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_CoeffLMul
import Definitions.hex_39.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_BaseAinfPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix

theorem P2M_period_ring_base_base_ainf___503719aa8bf5 (l : ℕ) [Fact l.Prime] : ∀ (g : GQ l), ∀ x ∈ Ainf' l, σB g x ∈ Ainf' l := by sorry

alias «period_ring_base».«base_ainf_σ» := P2M_period_ring_base_base_ainf___503719aa8bf5
