-- Prove2me | Theorems.hex_ef.hex_a7.Thm_GlobalTheory_T_galoisRepRankTwoTateDual_exists_no_eigenvalue_one
-- name    : GlobalTheory.T.galoisRepRankTwoTateDual_exists_no_eigenvalue_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:37:42.782659+00:00
-- url     : https://prove2.me/theorems/efa75ae7-ffb8-57db-a8b4-4aa3c163009a
-- title:
--   T: galois Rep Rank Two Tate Dual exists no eigenvalue one
-- statement:
--   The T construction uses the galois Rep Rank Two Tate Dual exists no eigenvalue one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisRepRankTwoTateDualExistsNoEigenvalueOneStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisRepRankTwoTateDualExistsNoEigenvalueOneStatement.lean#L9-L10

import Mathlib
import Definitions.hex_94.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisRepRankTwoTateDualExistsNoEigenvalueOne
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_dc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCommutatorDetNonzeroStatement
import Definitions.hex_0c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisRepRankTwoTateDualExistsNoEigenvalueOneStatement
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_68.hex_c8.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_dual1
import Theorems.hex_e2.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_dual1
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.galoisRepRankTwoTateDual_exists_no_eigenvalue_one : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (e : ℕ) (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l), Nf e S A W → ∃ g, (mat (dual1 W) g - 1).det ≠ 0 := by sorry
