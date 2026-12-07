-- Prove2me | Theorems.hex_e1.hex_88.Thm_P2M_GlobalTheory_GlEmbed_smul_mul_smul__0a341e0b12c7
-- name    : P2M_GlobalTheory_GlEmbed_smul_mul_smul__0a341e0b12c7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:00:11.071116+00:00
-- url     : https://prove2.me/theorems/e1880c49-bec0-59bf-81e7-4a5fe8294e91
-- title:
--   P2 M Global Theory Gl Embed smul mul smul  0a341e0b12c7: P2 M Global Theory Gl Embed smul mul smul  0a341e0b12c7
-- statement:
--   The P2 M Global Theory Gl Embed smul mul smul  0a341e0b12c7 construction uses the P2 M Global Theory Gl Embed smul mul smul  0a341e0b12c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis.lean#L22-L23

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

theorem P2M_GlobalTheory_GlEmbed_smul_mul_smul__0a341e0b12c7 (a b : A) (P Q : Matrix m m A) : (a • P) * (b • Q) = (a * b) • (P * Q) := by sorry

alias «GlobalTheory».«GlEmbed».«smul_mul_smul'» := P2M_GlobalTheory_GlEmbed_smul_mul_smul__0a341e0b12c7
