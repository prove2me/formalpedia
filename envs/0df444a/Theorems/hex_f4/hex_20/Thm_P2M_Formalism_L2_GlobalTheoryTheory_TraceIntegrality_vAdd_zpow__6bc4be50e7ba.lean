-- Prove2me | Theorems.hex_f4.hex_20.Thm_P2M_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_vAdd_zpow__6bc4be50e7ba
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_vAdd_zpow__6bc4be50e7ba
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:00:51.469308+00:00
-- url     : https://prove2.me/theorems/f4208996-5984-58e7-b894-338e8ba19ab6
-- title:
--   P2 M Formalism L2 Global Theory Theory Trace Integrality v Add zpow  6bc4be50e7ba: P2 M Formalism L2 Global Theory Theory Trace Integrality v Add zpow  6bc4be50e7ba
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Trace Integrality v Add zpow  6bc4be50e7ba construction uses the P2 M Formalism L2 Global Theory Theory Trace Integrality v Add zpow  6bc4be50e7ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMuFrames.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMuFrames.lean#L98-L100

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_f8.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMuFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.BasicNotions.SkeletonIndexLemmas
open Formalism.LFunctionChainParameters.slopeLatticeData (FinPl)
variable {K : Type} [Field K] [NumberField K]

theorem P2M_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_vAdd_zpow__6bc4be50e7ba (w : HeightOneSpectrum (𝓞 K)) (x : K) (m : ℤ) : vAdd w (x ^ m) = m * vAdd w x := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«TraceIntegrality».«vAdd_zpow'» := P2M_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_vAdd_zpow__6bc4be50e7ba
