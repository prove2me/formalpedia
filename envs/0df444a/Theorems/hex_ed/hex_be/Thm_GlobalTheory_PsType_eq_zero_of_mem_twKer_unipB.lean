-- Prove2me | Theorems.hex_ed.hex_be.Thm_GlobalTheory_PsType_eq_zero_of_mem_twKer_unipB
-- name    : GlobalTheory.PsType.eq_zero_of_mem_twKer_unipB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:56:26.663138+00:00
-- url     : https://prove2.me/theorems/edbe483e-6ee6-58a2-bddf-f164ab084afb
-- title:
--   Ps Type: eq zero of mem tw Ker unip B
-- statement:
--   The Ps Type construction uses the eq zero of mem tw Ker unip B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqZeroOfMemTwistedJacquetKernelUpperUnitriangula.lean#L18-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqZeroOfMemTwistedJacquetKernelUpperUnitriangula.lean#L18-L87

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_7a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JacquetKernelEigenvectorEqZeroOfConstCharacterStatement
import Definitions.hex_b0.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistedJacquetKernelTwoBlockUnipotentLeStagesStatement
import Definitions.hex_62.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JacquetModuleMaximalParabolicPrincipalSeriesTypeStatement
import Definitions.hex_6f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistedJacquetSurvivalProductOfTwoGroupsStatement
import Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeDataDependOnlyOnUnitsStatement
import Definitions.hex_78.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BlockDiagonalPrincipalSeriesCongruenceSubgroupSpStatement
import Definitions.hex_b3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterBlockDiagonalStatement
import Definitions.hex_34.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrderedCharacterFamilySplitsOrConstantOnUnitsStatement
import Definitions.hex_54.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterEqOneNearOneStatement
import Definitions.hex_2e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTrivialOnUnitsModConductorUnitCharacterValuePrStatement
import Definitions.hex_8e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqZeroOfMemTwistedJacquetKernelUpperUnitriangula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
open GlobalTheory GlobalTheory.PsType

theorem GlobalTheory.PsType.eq_zero_of_mem_twKer_unipB : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π → (∀ i, IsSmoothChar (ψ i)) → Ordered ψ → ∀ v ∈ twKer π (unipB k (Fin n)) 1, IsEig π (grp ψ) (theta ψ) v → v = 0 := by sorry
