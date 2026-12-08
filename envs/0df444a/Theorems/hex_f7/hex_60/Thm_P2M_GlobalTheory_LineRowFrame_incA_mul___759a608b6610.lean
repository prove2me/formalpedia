-- Prove2me | Theorems.hex_f7.hex_60.Thm_P2M_GlobalTheory_LineRowFrame_incA_mul___759a608b6610
-- name    : P2M_GlobalTheory_LineRowFrame_incA_mul___759a608b6610
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:46:30.282476+00:00
-- url     : https://prove2.me/theorems/f7605687-ce7d-5762-aa8a-0fea7d52b945
-- title:
--   P2 M Global Theory Line Row Frame inc A mul   759a608b6610: P2 M Global Theory Line Row Frame inc A mul   759a608b6610
-- statement:
--   The P2 M Global Theory Line Row Frame inc A mul   759a608b6610 construction uses the P2 M Global Theory Line Row Frame inc A mul   759a608b6610 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LineRowTranslationHeisenbergSplitPlace.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LineRowTranslationHeisenbergSplitPlace.lean#L40-L41

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_7d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousKappa
import Definitions.hex_f4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontrivia
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergFrameHalfInverse
import Definitions.hex_55.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineRowTranslationHeisenbergSplitPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LineRowFrame
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)

theorem P2M_GlobalTheory_LineRowFrame_incA_mul___759a608b6610 (a : D.host.E) (x : k) : incA D a * p.ι x = p.ι (p.pr a * x) := by sorry

alias «GlobalTheory».«LineRowFrame».«incA_mul_ι» := P2M_GlobalTheory_LineRowFrame_incA_mul___759a608b6610
