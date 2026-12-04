-- Prove2me | Theorems.hex_ee.hex_ef.Thm_GlobalTheory_AlgWtF_DDHw_rowAct_X
-- name    : GlobalTheory.AlgWtF.DDHw.rowAct_X
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:52:20.791202+00:00
-- url     : https://prove2.me/theorems/eeefee9d-b6f0-59e9-9342-44f6b2b52d87
-- title:
--   DDHw: row Act X
-- statement:
--   The DDHw construction uses the row Act X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightTensorDualRepDualHighestWeightAtEmbedding.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightTensorDualRepDualHighestWeightAtEmbedding.lean#L18-L20

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_34.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinBranching_ExtremalFactsProofA
import Definitions.hex_13.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTensorDualRepDualHighestWeightAtEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField ReciprocityTheory.Aut Formalism.AUTREP Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
open GlobalTheory GlobalTheory.AlgWtF GlobalTheory.AlgWtF.DDHw
variable (K : Type) [Field K]

theorem GlobalTheory.AlgWtF.DDHw.rowAct_X (r n : ℕ) (M : Matrix (Fin r) (Fin r) K) (v : Fin r × Fin n) :
    Formalism.GradedWeylDivisibility.rowAct K M (X v) = ∑ b : Fin r, C (M v.1 b) * X (b, v.2) := by sorry
