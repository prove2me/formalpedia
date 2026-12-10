-- Prove2me | Theorems.hex_f7.hex_fb.Thm_GlobalTheory_GLSlice_exists_block_poly
-- name    : GlobalTheory.GLSlice.exists_block_poly
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T06:35:46.179347+00:00
-- url     : https://prove2.me/theorems/f7fb2d83-e36a-5899-868f-5424fde53a75
-- title:
--   GLSlice: exists block poly
-- statement:
--   The GLSlice construction uses the exists block poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalFormsGlOfOpenLevel.lean#L158-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalFormsGlOfOpenLevel.lean#L158-L200

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_1b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeMulIncl
import Definitions.hex_50.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainMeasureFinite
import Definitions.hex_d3.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFundamentalDomainUnipotent
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensionalSpaceAutomorphicSmoothing
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_2f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegralStatement
import Definitions.hex_63.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermIntegralLeftInvariantStatement
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermModerateGrowthStatement
import Definitions.hex_5c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraCapelliUniformDiagonalBlocksStatement
import Definitions.hex_5f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSlowlyIncreasingKilledCapelliPoStatement
import Definitions.hex_d3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFormsGlOfOpenLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.LeviGA GlobalTheory.AutGrowth Polynomial
open Formalism.REAL (qdet)
open GlobalTheory GlobalTheory.GLSlice
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a b : ℕ}

theorem GlobalTheory.GLSlice.exists_block_poly {r : ℕ} (hr : r ≤ a) (Q : (E →+* ℂ) → ℂ → ℂ[X]) (hQ : ∀ τ u, Q τ u ≠ 0) :
    ∃ q : (E →+* ℂ) → ℂ → ℂ[X], (∀ τ u, q τ u ≠ 0) ∧ ∀ ψ : Sm E a,
      (∀ (y : BlockIx a r → Ad E) g, ψ.1 (unip y * g) = ψ.1 g) →
      (∀ τ u, aeval (qdet (Eop (a := a) τ) u) (Q τ u) ψ = 0) → ∀ τ u p,
        (aeval (qdet (fun i j : Fin r => Eop (a := a) τ (fstIx hr i) (fstIx hr j)) u) (q τ u) ψ).1 (blkGL hr p) = 0 ∧
        (aeval (qdet (fun i j : Fin (a - r) => Eop (a := a) τ (sndIx hr i) (sndIx hr j)) u) (q τ u) ψ).1
          (blkGL hr p) = 0 := by sorry
