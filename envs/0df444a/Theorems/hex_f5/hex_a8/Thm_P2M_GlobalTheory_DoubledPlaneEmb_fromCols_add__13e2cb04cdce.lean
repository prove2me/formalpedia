-- Prove2me | Theorems.hex_f5.hex_a8.Thm_P2M_GlobalTheory_DoubledPlaneEmb_fromCols_add__13e2cb04cdce
-- name    : P2M_GlobalTheory_DoubledPlaneEmb_fromCols_add__13e2cb04cdce
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:49.912247+00:00
-- url     : https://prove2.me/theorems/f5a86105-3721-52cd-8e1c-a0e9cc49dab0
-- title:
--   P2 M Global Theory Doubled Plane Emb from Cols add  13e2cb04cdce: P2 M Global Theory Doubled Plane Emb from Cols add  13e2cb04cdce
-- statement:
--   The P2 M Global Theory Doubled Plane Emb from Cols add  13e2cb04cdce construction uses the P2 M Global Theory Doubled Plane Emb from Cols add  13e2cb04cdce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L516-L518
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L516-L518

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTuple
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixXChar
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DoubledPlaneEmb
open Matrix
variable {A : Type} [CommRing A] {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
  {ι : Matrix m k A} {Q : Matrix k m A}

theorem P2M_GlobalTheory_DoubledPlaneEmb_fromCols_add__13e2cb04cdce {d : Type} (P R : Matrix d m A) (P' R' : Matrix d k A) :
    fromCols P P' + fromCols R R' = fromCols (P + R) (P' + R') := by sorry

alias «GlobalTheory».«DoubledPlaneEmb».«fromCols_add'» := P2M_GlobalTheory_DoubledPlaneEmb_fromCols_add__13e2cb04cdce
