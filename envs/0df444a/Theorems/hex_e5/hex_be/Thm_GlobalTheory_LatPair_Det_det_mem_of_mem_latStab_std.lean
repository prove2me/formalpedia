-- Prove2me | Theorems.hex_e5.hex_be.Thm_GlobalTheory_LatPair_Det_det_mem_of_mem_latStab_std
-- name    : GlobalTheory.LatPair.Det.det_mem_of_mem_latStab_std
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:04:48.497418+00:00
-- url     : https://prove2.me/theorems/e5bed37f-f7d3-5522-b3c8-ebfe3eb977fe
-- title:
--   Det: det mem of mem lat Stab std
-- statement:
--   The Det construction uses the det mem of mem lat Stab std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedCharacterDetLatticeStabilizerEqOne.lean#L12-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedCharacterDetLatticeStabilizerEqOne.lean#L12-L45

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_1f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedCharacterDetLatticeStabilizerEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinPl GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing Matrix
open scoped Pointwise
open GlobalTheory GlobalTheory.LatPair GlobalTheory.LatPair.Det
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.LatPair.Det.det_mem_of_mem_latStab_std {g : GL n k} (hg : g ∈ latStab (stdLat k n)) : g.val.det ∈ 𝒪[k] := by sorry
