-- Prove2me | Theorems.hex_f6.hex_fe.Thm_P2M_GlobalTheory_InertCellLocal_toBlocks___conj_2ed38b4b263f
-- name    : P2M_GlobalTheory_InertCellLocal_toBlocks___conj_2ed38b4b263f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:06:53.984632+00:00
-- url     : https://prove2.me/theorems/f6fe93de-c9de-53ca-baa2-61b89c21c22a
-- title:
--   P2 M Global Theory Inert Cell Local to Blocks   conj 2ed38b4b263f: P2 M Global Theory Inert Cell Local to Blocks   conj 2ed38b4b263f
-- statement:
--   The P2 M Global Theory Inert Cell Local to Blocks   conj 2ed38b4b263f construction uses the P2 M Global Theory Inert Cell Local to Blocks   conj 2ed38b4b263f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceBigCellLocalUnitaryDecomposition.lean#L70-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceBigCellLocalUnitaryDecomposition.lean#L70-L78

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockOfMatrix
import Definitions.hex_49.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLocalFieldDataExists
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_8f.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InLat2
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceBigCellLocalUnitaryDecomposition
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertCellLocal
open Matrix GlobalTheory.InertBigCell
variable {K : Type} [Field K] {d : ℕ}

theorem P2M_GlobalTheory_InertCellLocal_toBlocks___conj_2ed38b4b263f (b : GL (Fin d) K) (Y : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) K) :
    (wMi b * Y * wM b).toBlocks₁₁ = ((b⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) *
      ((2 : K)⁻¹ • (Y.toBlocks₁₁ + Y.toBlocks₁₂ + Y.toBlocks₂₁ + Y.toBlocks₂₂)) * (b : Matrix (Fin d) (Fin d) K) := by sorry

alias «GlobalTheory».«InertCellLocal».«toBlocks₁₁_conj» := P2M_GlobalTheory_InertCellLocal_toBlocks___conj_2ed38b4b263f
