-- Prove2me | Theorems.hex_f7.hex_e7.Thm_GlobalTheory_BranchFormula_coefLast_ten
-- name    : GlobalTheory.BranchFormula.coefLast_ten
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:20:12.916226+00:00
-- url     : https://prove2.me/theorems/f7e7080b-b210-528a-a2c7-4bb339ccde7b
-- title:
--   Branch Formula: coef Last ten
-- statement:
--   The Branch Formula construction uses the coef Last ten property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StatementWithTransposeOfBranching.lean#L368-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StatementWithTransposeOfBranching.lean#L368-L377

import Mathlib
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
import Definitions.hex_fa.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightedLeadingTermSplitZMinor
import Definitions.hex_79.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EquivariantMapEqSmul
import Definitions.hex_cb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsBasisAtBlock
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NonnegSubOfLt
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.BranchFormula
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance
open Formalism.MainNotions.PrimeDegreeVariant (embGL lastGL)

theorem GlobalTheory.BranchFormula.coefLast_ten {K ι : Type} [Field K] [Fintype ι] {N n : ℕ} (hN : N = n + 1) (b : ι → Fin n → ℕ)
    (f : ι → MvPolynomial (Fin N × Fin N) K) :
    coefLast hN b (ten f) = ten fun τ => rename (Prod.snd : Unit × Fin n × Fin n → Fin n × Fin n)
      (coefLast hN (fun _ : Unit => b τ) (rename (fun v : Fin N × Fin N => (((), v) : Unit × Fin N × Fin N)) (f τ))) := by sorry
