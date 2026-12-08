-- Prove2me | Theorems.hex_f1.hex_73.Thm_P2M_GlobalTheory_LocMod_LinSpace_heisO_smul__2a1fdac362ab
-- name    : P2M_GlobalTheory_LocMod_LinSpace_heisO_smul__2a1fdac362ab
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T22:18:31.97892+00:00
-- url     : https://prove2.me/theorems/f1732b82-cbc3-5111-a659-c973e515febe
-- title:
--   P2 M Global Theory Loc Mod Lin Space heis O smul  2a1fdac362ab: P2 M Global Theory Loc Mod Lin Space heis O smul  2a1fdac362ab
-- statement:
--   The P2 M Global Theory Loc Mod Lin Space heis O smul  2a1fdac362ab construction uses the P2 M Global Theory Loc Mod Lin Space heis O smul  2a1fdac362ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitLocalPlaceLocalModelsLinearSubspace.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitLocalPlaceLocalModelsLinearSubspace.lean#L18-L20

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_7a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLocalPlaceLocalModelsLinearSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.SeeSaw GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.LinSpace
variable {D : D7}

theorem P2M_GlobalTheory_LocMod_LinSpace_heisO_smul__2a1fdac362ab (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (u : WO S T) (c : ℂ) (f : WO S T → ℂ) :
    heisO ψ S T u (c • f) = c • heisO ψ S T u f := by sorry

alias «GlobalTheory».«LocMod».«LinSpace».«heisO_smul'» := P2M_GlobalTheory_LocMod_LinSpace_heisO_smul__2a1fdac362ab
