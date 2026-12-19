-- Prove2me | Theorems.hex_f4.hex_2a.Thm_GlobalTheory_T_tateDual_cocycle_coboundary_of_vanish_on_fixing
-- name    : GlobalTheory.T.tateDual_cocycle_coboundary_of_vanish_on_fixing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T06:41:53.045776+00:00
-- url     : https://prove2.me/theorems/f42af09a-fa76-5c45-9cff-e870986c1980
-- title:
--   T: tate Dual cocycle coboundary of vanish on fixing
-- statement:
--   The T construction uses the tate Dual cocycle coboundary of vanish on fixing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TateDualCocycleCoboundaryOfVanishOnFixingStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TateDualCocycleCoboundaryOfVanishOnFixingStatement.lean#L7-L8

import Mathlib
import Definitions.hex_93.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateDualCocycleCoboundaryOfVanishOnFixing
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateDualCocycleCoboundaryOfVanishOnFixingStatement
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_c1.hex_dd.Thm_Formalism_FourierDecayAlt_P_Qx5_Z1
import Theorems.hex_68.hex_c8.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_dual1
import Theorems.hex_e2.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_dual1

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

theorem GlobalTheory.T.tateDual_cocycle_coboundary_of_vanish_on_fixing : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (e : ℕ) (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l), Nf e S A W → ∀ z ∈ Z1 (Loc.colRep (dual1 W)), (∀ g ∈ N0g W, z g = 0) → z ∈ ReciprocityTheory.Gal.B1 (Loc.colRep (dual1 W)) := by sorry
