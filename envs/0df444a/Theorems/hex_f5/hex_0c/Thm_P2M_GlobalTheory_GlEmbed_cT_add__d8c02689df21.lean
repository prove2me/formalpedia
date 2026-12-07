-- Prove2me | Theorems.hex_f5.hex_0c.Thm_P2M_GlobalTheory_GlEmbed_cT_add__d8c02689df21
-- name    : P2M_GlobalTheory_GlEmbed_cT_add__d8c02689df21
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T20:59:19.372487+00:00
-- url     : https://prove2.me/theorems/f50cd457-9e99-50ac-a807-fee6a17ed300
-- title:
--   P2 M Global Theory Gl Embed c T add  d8c02689df21: P2 M Global Theory Gl Embed c T add  d8c02689df21
-- statement:
--   The P2 M Global Theory Gl Embed c T add  d8c02689df21 construction uses the P2 M Global Theory Gl Embed c T add  d8c02689df21 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis.lean#L16-L17

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_66.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl ValuativeRel NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GlEmbed
variable {A k : Type} [CommRing A] [Field k] {m : Type} [Fintype m] [DecidableEq m]

theorem P2M_GlobalTheory_GlEmbed_cT_add__d8c02689df21 (c : A →+* A) (X Y : Matrix m m A) : Formalism.UG.cT c (X + Y) = Formalism.UG.cT c X + Formalism.UG.cT c Y := by sorry

alias «GlobalTheory».«GlEmbed».«cT_add'» := P2M_GlobalTheory_GlEmbed_cT_add__d8c02689df21
