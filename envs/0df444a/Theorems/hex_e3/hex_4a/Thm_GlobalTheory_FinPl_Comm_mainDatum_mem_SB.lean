-- Prove2me | Theorems.hex_e3.hex_4a.Thm_GlobalTheory_FinPl_Comm_mainDatum_mem_SB
-- name    : GlobalTheory.FinPl.Comm.mainDatum_mem_SB
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:45:03.589571+00:00
-- url     : https://prove2.me/theorems/e34a1677-2076-51d6-9ada-1b6761f939fa
-- title:
--   Comm: main Datum mem SB
-- statement:
--   The Comm construction uses the main Datum mem SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GluedLatticeDatumMainPartMemSchwartzBruhat.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GluedLatticeDatumMainPartMemSchwartzBruhat.lean#L9-L19

import Mathlib
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
import Definitions.hex_ba.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GluedLatticeDatumMainPartMemSchwartzBruhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix IsLocalRing GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (cosetInd mainDatum qvec)
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Comm

theorem GlobalTheory.FinPl.Comm.mainDatum_mem_SB (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n n' : Type) [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] (q : Unif k) (χ : AddChar 𝓀[k] ℂ)
    (ε : 𝓀[k]ˣ) (P : Pair k n') (Q : Pair k n) : mainDatum q χ ε P Q ∈ SB (Matrix n n' k) := by sorry
