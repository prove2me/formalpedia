-- Prove2me | Theorems.hex_f6.hex_4f.Thm_P2M_GlobalTheory_LocSympl_conj___mul___c77c9f1d869d
-- name    : P2M_GlobalTheory_LocSympl_conj___mul___c77c9f1d869d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:55:54.164194+00:00
-- url     : https://prove2.me/theorems/f64fc1a8-7ea0-50bd-9037-b379a886c722
-- title:
--   P2 M Global Theory Loc Sympl conj   mul   c77c9f1d869d: P2 M Global Theory Loc Sympl conj   mul   c77c9f1d869d
-- statement:
--   The P2 M Global Theory Loc Sympl conj   mul   c77c9f1d869d construction uses the P2 M Global Theory Loc Sympl conj   mul   c77c9f1d869d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergFrameHalfInverse.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergFrameHalfInverse.lean#L30-L33

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergFrameHalfInverse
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
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocSympl
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_LocSympl_conj___mul___c77c9f1d869d (p : Place D k) (u v : k) : cA D (p.ι u) * p.ι v = 0 := by sorry

alias «GlobalTheory».«LocSympl».«conj_ι_mul_ι» := P2M_GlobalTheory_LocSympl_conj___mul___c77c9f1d869d
