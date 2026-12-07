-- Prove2me | Theorems.hex_e0.hex_71.Thm_P2M_period_ring_base_BaseC___aB_6686263a62a6
-- name    : P2M_period_ring_base_BaseC___aB_6686263a62a6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:06:01.276862+00:00
-- url     : https://prove2.me/theorems/e071b94b-5b12-5638-a9f9-b3a31472fc60
-- title:
--   P2 M period ring base Base C   a B 6686263a62a6: P2 M period ring base Base C   a B 6686263a62a6
-- statement:
--   The P2 M period ring base Base C   a B 6686263a62a6 construction uses the P2 M period ring base Base C   a B 6686263a62a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/AinfPlusInjectivity/ABInjective.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/AinfPlusInjectivity/ABInjective.lean#L47-L51

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_33.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_ABInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open period_ring_base.BaseC
variable {l : ℕ} [Fact l.Prime]

theorem P2M_period_ring_base_BaseC___aB_6686263a62a6 (g : GQ l) (a : AInf ℂ_[l] l) : ∃ a' : AInf ℂ_[l] l, σB g (aB l a) = aB l a' := by sorry

alias «period_ring_base».«BaseC».«σ_aB» := P2M_period_ring_base_BaseC___aB_6686263a62a6
