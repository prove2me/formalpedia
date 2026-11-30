-- Prove2me | Theorems.hex_f4.hex_f5.Thm_GlobalTheory_CompanionTheory_IwahoriCount_iwahoriCoset_mul
-- name    : GlobalTheory.CompanionTheory.IwahoriCount.iwahoriCoset_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:32:45.562523+00:00
-- url     : https://prove2.me/theorems/f4f5ea56-bfac-55bd-a1a4-1e19aec2bfdf
-- title:
--   Iwahori Count: iwahori Coset mul
-- statement:
--   The Iwahori Count construction uses the iwahori Coset mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CosetCountTail.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CosetCountTail.lean#L31-L34

import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriTraceOfBorelCasselman
import Definitions.hex_9d.hex_dd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideExtra
import Definitions.hex_88.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCountTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.IwahoriTraceProof
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwahoriCount
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem GlobalTheory.CompanionTheory.IwahoriCount.iwahoriCoset_mul {t : Fin n → kˣ} {g i : GL (Fin n) k} (hg : g ∈ iwahoriCoset t)
    (hi : i ∈ iwahori k (Fin n)) : g * i ∈ iwahoriCoset t := by sorry
