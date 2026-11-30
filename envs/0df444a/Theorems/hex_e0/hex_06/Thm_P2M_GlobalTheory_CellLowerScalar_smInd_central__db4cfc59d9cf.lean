-- Prove2me | Theorems.hex_e0.hex_06.Thm_P2M_GlobalTheory_CellLowerScalar_smInd_central__db4cfc59d9cf
-- name    : P2M_GlobalTheory_CellLowerScalar_smInd_central__db4cfc59d9cf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:43.166125+00:00
-- url     : https://prove2.me/theorems/e006ffec-62bb-5c1a-9898-8e7740db28d2
-- title:
--   P2 M Global Theory Cell Lower Scalar sm Ind central  db4cfc59d9cf: P2 M Global Theory Cell Lower Scalar sm Ind central  db4cfc59d9cf
-- statement:
--   The P2 M Global Theory Cell Lower Scalar sm Ind central  db4cfc59d9cf construction uses the P2 M Global Theory Cell Lower Scalar sm Ind central  db4cfc59d9cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorScalarAction.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorScalarAction.lean#L18-L27

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarAction
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.CellLowerScalar
open GlobalTheory.SplitWeil

theorem P2M_GlobalTheory_CellLowerScalar_smInd_central__db4cfc59d9cf {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup W]
    [Module ℂ W] (H : Subgroup G) (σ : Representation ℂ H W) (z : G) (hz : z ∈ H)
    (hcen : ∀ x, x * z = z * x) (c : ℂ) (hc : ∀ w, σ ⟨z, hz⟩ w = c • w) (F : smoothPart (ind H σ)) :
    smInd H σ z F = c • F := by sorry

alias «GlobalTheory».«CellLowerScalar».«smInd_central'» := P2M_GlobalTheory_CellLowerScalar_smInd_central__db4cfc59d9cf
