-- Prove2me | Theorems.hex_de.hex_b1.Thm_P2M_period_ring_base_BaseA_isCrisDR___041f9a8aab5f
-- name    : P2M_period_ring_base_BaseA_isCrisDR___041f9a8aab5f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:01:16.349568+00:00
-- url     : https://prove2.me/theorems/deb15dd4-8bf4-58af-a741-b7cec27296b0
-- title:
--   P2 M period ring base Base A is Cris DR   041f9a8aab5f: P2 M period ring base Base A is Cris DR   041f9a8aab5f
-- statement:
--   The P2 M period ring base Base A is Cris DR   041f9a8aab5f construction uses the P2 M period ring base Base A is Cris DR   041f9a8aab5f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/FixedBaseSurjectivity/GaloisPeriodCyclotomic.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/FixedBaseSurjectivity/GaloisPeriodCyclotomic.lean#L20-L20

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_3f.hex_f7.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FundIotaTANeZero
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_b7.hex_66.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AwayExistsSelf
import Definitions.hex_44.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_GaloisPeriodCyclotomic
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
open period_ring_base.BaseA
variable (l : ℕ) [Fact l.Prime]

theorem P2M_period_ring_base_BaseA_isCrisDR___041f9a8aab5f : IsCrisDR l (ι l) := by sorry

alias «period_ring_base».«BaseA».«isCrisDR_ι» := P2M_period_ring_base_BaseA_isCrisDR___041f9a8aab5f
