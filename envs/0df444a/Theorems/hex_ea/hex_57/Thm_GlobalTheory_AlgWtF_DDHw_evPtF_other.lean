-- Prove2me | Theorems.hex_ea.hex_57.Thm_GlobalTheory_AlgWtF_DDHw_evPtF_other
-- name    : GlobalTheory.AlgWtF.DDHw.evPtF_other
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:56:55.187578+00:00
-- url     : https://prove2.me/theorems/ea57eb82-df4f-4010-a1c7-5191cc1ed1ac
-- title:
--   DDHw: ev Pt F other
-- statement:
--   The DDHw construction uses the ev Pt F other property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightTensorDualRepDualHighestWeightAtEmbedding.lean#L344-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightTensorDualRepDualHighestWeightAtEmbedding.lean#L344-L347

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_34.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinBranching_ExtremalFactsProofA
import Definitions.hex_13.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTensorDualRepDualHighestWeightAtEmbedding
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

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
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι] {K : Type} [Field K]

theorem GlobalTheory.AlgWtF.DDHw.evPtF_other (c : L →+* L) (τ σ : L →+* K) (B : GL (Fin n) K) (h1 : σ ≠ τ) (h2 : σ ≠ τ.comp c) :
    (Matrix.of fun a b => Formalism.L2.NX.evPtF c τ B (σ, a, b)) = (1 : Matrix (Fin n) (Fin n) K) := by sorry
