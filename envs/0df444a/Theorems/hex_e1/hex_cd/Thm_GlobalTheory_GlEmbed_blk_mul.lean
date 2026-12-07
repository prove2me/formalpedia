-- Prove2me | Theorems.hex_e1.hex_cd.Thm_GlobalTheory_GlEmbed_blk_mul
-- name    : GlobalTheory.GlEmbed.blk_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T20:59:35.149501+00:00
-- url     : https://prove2.me/theorems/e1cd5423-3306-5626-93e2-ac736995512e
-- title:
--   Gl Embed: blk mul
-- statement:
--   The Gl Embed construction uses the blk mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis.lean#L25-L36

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

theorem GlobalTheory.GlEmbed.blk_mul (e f u : A) (hef : e * f = 0) (hue : u * e = 0) (huf : u * f = 0) (huu : u * u = u)
    {X1 Y1 X2 Y2 M : Matrix m m A} (h1 : e • X1 = X1) (h2 : f • Y1 = Y1) (h3 : e • X2 = X2) (h4 : f • Y2 = Y2) :
    (X1 + Y1 + u • M) * (X2 + Y2 + u • 1) = X1 * X2 + Y1 * Y2 + u • M := by sorry
