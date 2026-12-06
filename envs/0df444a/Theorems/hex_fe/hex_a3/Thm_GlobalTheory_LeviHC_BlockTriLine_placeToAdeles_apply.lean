-- Prove2me | Theorems.hex_fe.hex_a3.Thm_GlobalTheory_LeviHC_BlockTriLine_placeToAdeles_apply
-- name    : GlobalTheory.LeviHC.BlockTriLine.placeToAdeles_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:36:31.354377+00:00
-- url     : https://prove2.me/theorems/fea34a4e-8a94-52c8-8ce1-a8d28f59d76e
-- title:
--   Block Tri Line: place To Adeles apply
-- statement:
--   The Block Tri Line construction uses the place To Adeles apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeBlockConjugate.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeBlockConjugate.lean#L82-L85

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_74.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeBlockConjugate
import Theorems.hex_57.hex_0c.Thm_GlobalTheory_AutFunCompare_sgW_mul
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.BlockTriLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {w : InfinitePlace F}

theorem GlobalTheory.LeviHC.BlockTriLine.placeToAdeles_apply (x : w.Completion ⊗[F] E) :
    placeToAdeles F E w x = GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.tensNU (R' := AF F) (LinearMap.inl F (Ainf F) (Af F))
      (fun _ _ => Prod.ext rfl (mul_zero _).symm)
      (GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.tensNU (GlobalTheory.AutFunCompare.sgW w) (GlobalTheory.AutFunCompare.sgW_mul w) x) := by sorry
