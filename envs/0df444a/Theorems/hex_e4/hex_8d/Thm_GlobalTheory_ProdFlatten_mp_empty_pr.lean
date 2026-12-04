-- Prove2me | Theorems.hex_e4.hex_8d.Thm_GlobalTheory_ProdFlatten_mp_empty_pr
-- name    : GlobalTheory.ProdFlatten.mp_empty_pr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:31:28.156483+00:00
-- url     : https://prove2.me/theorems/e48d7300-4407-5d60-92ef-c05ac2e25457
-- title:
--   Prod Flatten: mp empty pr
-- statement:
--   The Prod Flatten construction uses the mp empty pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParabolicInductionInStagesProductOfProducts.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParabolicInductionInStagesProductOfProducts.lean#L79-L81

import Mathlib
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdCompCongr
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.ProdReorder
open GlobalTheory GlobalTheory.ProdFlatten
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
attribute [instance] BR.ac BR.smul
attribute [local semireducible] _root_.GlobalTheory.ProdFlatten.one _root_.GlobalTheory.ProdFlatten.two _root_.GlobalTheory.ProdFlatten.mp _root_.GlobalTheory.ProdFlatten.pr _root_.GlobalTheory.ProdFlatten.Iso _root_.GlobalTheory.ProdFlatten.Sm

theorem GlobalTheory.ProdFlatten.mp_empty_pr {M : ℕ} (N : Fin 0 → ℕ) (hM : ∑ i, N i = M) (A : ∀ i, BR k (N i)) (y : Fin 0 → IrrGL k)
    (hy : ∑ i, (y i).1 = M) : Iso (mp N hM A) (pr y hy) := by sorry
