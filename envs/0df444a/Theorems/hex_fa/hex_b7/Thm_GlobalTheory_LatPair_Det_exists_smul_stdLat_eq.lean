-- Prove2me | Theorems.hex_fa.hex_b7.Thm_GlobalTheory_LatPair_Det_exists_smul_stdLat_eq
-- name    : GlobalTheory.LatPair.Det.exists_smul_stdLat_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:04:27.987973+00:00
-- url     : https://prove2.me/theorems/fab70b2d-57e3-5783-bc9d-0c4c1e22bd40
-- title:
--   Det: exists smul std Lat eq
-- statement:
--   The Det construction uses the exists smul std Lat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedCharacterDetLatticeStabilizerEqOne.lean#L47-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedCharacterDetLatticeStabilizerEqOne.lean#L47-L89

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

theorem GlobalTheory.LatPair.Det.exists_smul_stdLat_eq (L : Submodule 𝒪[k] (n → k)) [L.IsLattice k] : ∃ h : GL n k, h • stdLat k n = L := by sorry
