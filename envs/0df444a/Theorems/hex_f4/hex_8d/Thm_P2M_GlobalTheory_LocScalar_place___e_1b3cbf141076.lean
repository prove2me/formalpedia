-- Prove2me | Theorems.hex_f4.hex_8d.Thm_P2M_GlobalTheory_LocScalar_place___e_1b3cbf141076
-- name    : P2M_GlobalTheory_LocScalar_place___e_1b3cbf141076
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:42:14.001039+00:00
-- url     : https://prove2.me/theorems/f48d322a-185a-5b1d-9e42-68d6c6739e08
-- title:
--   P2 M Global Theory Loc Scalar place   e 1b3cbf141076: P2 M Global Theory Loc Scalar place   e 1b3cbf141076
-- statement:
--   The P2 M Global Theory Loc Scalar place   e 1b3cbf141076 construction uses the P2 M Global Theory Loc Scalar place   e 1b3cbf141076 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSplitLocalSupportedScalarComponent.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSplitLocalSupportedScalarComponent.lean#L23-L25

import Definitions.hex_2f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LawLoc
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent
import Definitions.hex_db.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitLocalSupportedScalarComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod GlobalTheory.LocOm
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocScalar

theorem P2M_GlobalTheory_LocScalar_place___e_1b3cbf141076 {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (p : Place D k) : p.π p.e = 1 := by sorry

alias «GlobalTheory».«LocScalar».«place_π_e» := P2M_GlobalTheory_LocScalar_place___e_1b3cbf141076
