-- Prove2me | Theorems.hex_f2.hex_85.Thm_GlobalTheory_CompanionTheory_FinitePart_mem_of_toL2_mem_irreducible
-- name    : GlobalTheory.CompanionTheory.FinitePart.mem_of_toL2_mem_irreducible
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T22:26:14.465412+00:00
-- url     : https://prove2.me/theorems/f2856a48-dbdf-5c85-b7d6-97c42a12f1d5
-- title:
--   Finite Part: mem of to L2 mem irreducible
-- statement:
--   The Finite Part construction uses the mem of to L2 mem irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemOfToL2MemIrreducible.lean#L109-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemOfToL2MemIrreducible.lean#L109-L226

import Mathlib
import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_00.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieSkewAdjointMatrix
import Definitions.hex_6a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNonnegBump
import Definitions.hex_19.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConvolutionCompactStatement
import Definitions.hex_29.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormalisedCuspFormL2Bounded
import Definitions.hex_1f.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantOfLieOneLEqZero
import Definitions.hex_36.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalKTypeFiniteStatement
import Definitions.hex_ef.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSmoothModuleUnique
import Definitions.hex_8c.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFiniteVectorsHoldsStatement
import Definitions.hex_17.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleCuspidalFormL2Mem
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_19.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemOfToL2MemIrreducible
import Theorems.hex_d0.hex_d2.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsInvariant_topologicalClosure
import Theorems.hex_4a.hex_2e.Thm_GlobalTheory_LatVecPair_classes
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CompanionTheory.IrredMod
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinitePart
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
  {μ : Measure (GA E a)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

theorem GlobalTheory.CompanionTheory.FinitePart.mem_of_toL2_mem_irreducible {W : Submodule ℂ (Sm E a)} (hW : IsStable W) (hWa : ∀ φ ∈ W, IsAutForm φ)
    (hWm : ∀ φ ∈ W, MemL2Quotient (latticeGL E a) μ φ.1) {C H : Submodule ℂ (L2 (latticeGL E a) μ)}
    (hC : IsSubrep (R (latticeGL E a) μ) C) (hcl : (classes W μ).topologicalClosure = C)
    (hcusp : H ≤ L2cusp μ) (hirr : IsIrredSubrep (R (latticeGL E a) μ) H) (hHC : H ≤ C)
    (hinj : ∀ ψ : W, toL2ₗ μ W hWm ψ ∈ Hᗮ → ψ = 0)
    (φ : Sm E a) (hφ : IsAutForm φ) (h : MemL2Quotient (latticeGL E a) μ φ.1) (hH : h.toL2 ∈ H) : φ ∈ W := by sorry
