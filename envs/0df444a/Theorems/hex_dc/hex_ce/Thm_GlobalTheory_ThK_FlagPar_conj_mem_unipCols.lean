-- Prove2me | Theorems.hex_dc.hex_ce.Thm_GlobalTheory_ThK_FlagPar_conj_mem_unipCols
-- name    : GlobalTheory.ThK.FlagPar.conj_mem_unipCols
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:08:32.082304+00:00
-- url     : https://prove2.me/theorems/dcce93cc-f0d5-5712-a73e-144fa8e30795
-- title:
--   Flag Par: conj mem unip Cols
-- statement:
--   The Flag Par construction uses the conj mem unip Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipParLeUnipFlag.lean#L123-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipParLeUnipFlag.lean#L123-L128

import Mathlib
import Definitions.hex_ba.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbZero
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FlagPar
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d r m : ℕ} {J : Matrix (Fin d) (Fin d) E} {X : Matrix (Fin d) (Fin r) (AE F E)}
  {I : Matrix (Fin d) (Fin m) (AE F E)}

theorem GlobalTheory.ThK.FlagPar.conj_mem_unipCols {p n : UA σ J} (hp : p ∈ stabCols σ J X I) (hn : n ∈ unipCols σ J X I) :
    p * n * p⁻¹ ∈ unipCols σ J X I := by sorry
