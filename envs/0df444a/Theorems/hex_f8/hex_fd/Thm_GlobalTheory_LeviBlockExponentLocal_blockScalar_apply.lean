-- Prove2me | Theorems.hex_f8.hex_fd.Thm_GlobalTheory_LeviBlockExponentLocal_blockScalar_apply
-- name    : GlobalTheory.LeviBlockExponentLocal.blockScalar_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:50:54.281297+00:00
-- url     : https://prove2.me/theorems/f8fd3a7f-d7f3-5f75-81f9-6e55cd166697
-- title:
--   Levi Block Exponent Local: block Scalar apply
-- statement:
--   The Levi Block Exponent Local construction uses the block Scalar apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorOfCharCentral.lean#L75-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorOfCharCentral.lean#L75-L80

import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_16.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory.SmGL GlobalTheory.PRep
open GlobalTheory GlobalTheory.LeviBlockExponentLocal
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LeviBlockExponentLocal.blockScalar_apply (N i : ℕ) (ϖ : kˣ) (j : Fin (i + 2)) :
    blockScalar₂ k N i ϖ j = Matrix.GeneralLinearGroup.scalar _ (if j = ⟨i, by omega⟩ then ϖ else 1) := by sorry
