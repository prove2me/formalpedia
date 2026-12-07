-- Prove2me | Theorems.hex_e1.hex_a8.Thm_GlobalTheory_MixedCell_isIrreducible
-- name    : GlobalTheory.MixedCell.isIrreducible
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:05:49.9634+00:00
-- url     : https://prove2.me/theorems/e1a89083-36e2-5ecb-8156-3cc2c1848b44
-- title:
--   Mixed Cell: is Irreducible
-- statement:
--   The Mixed Cell construction uses the is Irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIrreducible.lean#L24-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIrreducible.lean#L24-L117

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_cd.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolicStatement
import Definitions.hex_ba.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolicRightStatement
import Definitions.hex_47.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialLeftStatement
import Definitions.hex_94.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialRightStatement
import Definitions.hex_1e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetDetPairFiltrationLeftStatement
import Definitions.hex_7b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetDetPairFiltrationRightStatement
import Definitions.hex_72.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetDetPairFiltrationSwapLeftStatement
import Definitions.hex_00.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetDetPairFiltrationSwapRightStatement
import Definitions.hex_6b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetPairInducedNontrivialStatement
import Definitions.hex_9b.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIrreducible
import Theorems.hex_c8.hex_c4.Thm_GlobalTheory_LeftEndJacquet_isIrreducible
import Theorems.hex_00.hex_d8.Thm_GlobalTheory_LocGL_HasSupport_isIrreducible
import Theorems.hex_75.hex_f3.Thm_GlobalTheory_RightEnd_isIrreducible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open GlobalTheory GlobalTheory.MixedCell
open GlobalTheory.Published

theorem GlobalTheory.MixedCell.isIrreducible : GlobalTheory.Published.GeometricLemmaFiltration → GlobalTheory.Published.BernsteinZelevinskyFiniteness →
    GlobalTheory.Published.BernsteinUnitaryProductIrreducible →
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (x y : ℕ), x ≠ y → ∀ (α β : kˣ →* ℂˣ), IsSmoothChar α → IsSmoothChar β →
    (∀ t, ‖((α t : ℂˣ) : ℂ)‖ = 1) → (∀ t, ‖((β t : ℂˣ) : ℂ)‖ = 1) →
    (prod₂ (detRep (Fin x) (α * absPow k (1 / 2))) (detRep (Fin y) (β * absPow k (-(1 / 2))))).IsIrreducible ∧
    (prod₂ (detRep (Fin x) (α * absPow k (-(1 / 2)))) (detRep (Fin y) (β * absPow k (1 / 2)))).IsIrreducible := by sorry
