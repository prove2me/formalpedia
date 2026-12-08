-- Prove2me | Theorems.hex_eb.hex_31.Thm_P2M_GlobalTheory_FinPl_ExtZero_RowSB_halfInd_eq_one_iff__59a20a2d4fe4
-- name    : P2M_GlobalTheory_FinPl_ExtZero_RowSB_halfInd_eq_one_iff__59a20a2d4fe4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:31:33.106956+00:00
-- url     : https://prove2.me/theorems/eb31bfd9-2ef2-555b-b9d3-8ca17fa674aa
-- title:
--   P2 M Global Theory Fin Pl Ext Zero Row SB half Ind eq one iff  59a20a2d4fe4: P2 M Global Theory Fin Pl Ext Zero Row SB half Ind eq one iff  59a20a2d4fe4
-- statement:
--   The P2 M Global Theory Fin Pl Ext Zero Row SB half Ind eq one iff  59a20a2d4fe4 construction uses the P2 M Global Theory Fin Pl Ext Zero Row SB half Ind eq one iff  59a20a2d4fe4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSchwartzBruhatHalfTargetBoxDualIndicator.lean#L100-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSchwartzBruhatHalfTargetBoxDualIndicator.lean#L100-L103

import Mathlib
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatIndLastKerRow
import Definitions.hex_d9.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatHalfTargetBoxDualIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer InDual)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.ExtZero
open GlobalTheory.FinPl.ExtZero.RowSB
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {p : SplitPt D k} {n : Type} [Fintype n] [DecidableEq n]

theorem P2M_GlobalTheory_FinPl_ExtZero_RowSB_halfInd_eq_one_iff__59a20a2d4fe4 {e : AE D} {a b : ℕ} (Λ : AddSubgroup (Mx D a b)) (t : Mx D a b) :
    halfInd e Λ t = 1 ↔ t ∈ Λ ∧ IsHalf e t := by sorry

alias «GlobalTheory».«FinPl».«ExtZero».«RowSB».«halfInd_eq_one_iff'» := P2M_GlobalTheory_FinPl_ExtZero_RowSB_halfInd_eq_one_iff__59a20a2d4fe4
