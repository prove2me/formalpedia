-- Prove2me | Theorems.hex_e7.hex_50.Thm_P2M_GlobalTheory_Ord2_DualCont_cyc_cont__5bbaef2015fd
-- name    : P2M_GlobalTheory_Ord2_DualCont_cyc_cont__5bbaef2015fd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T11:38:52.365883+00:00
-- url     : https://prove2.me/theorems/e75084e9-7279-5fc8-9d0e-a29ed76c3d87
-- title:
--   P2 M Global Theory Ord2 Dual Cont cyc cont  5bbaef2015fd: P2 M Global Theory Ord2 Dual Cont cyc cont  5bbaef2015fd
-- statement:
--   The P2 M Global Theory Ord2 Dual Cont cyc cont  5bbaef2015fd construction uses the P2 M Global Theory Ord2 Dual Cont cyc cont  5bbaef2015fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousGaloisRepRankTwoTateDualOfOrdinaryNorm.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousGaloisRepRankTwoTateDualOfOrdinaryNorm.lean#L9-L11

import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_e6.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousGaloisRepRankTwoTateDualOfOrdinaryNorm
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
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.DualCont

theorem P2M_GlobalTheory_Ord2_DualCont_cyc_cont__5bbaef2015fd {Ω : Type} [Field Ω] [Algebra ℚ Ω] (l : ℕ) [Fact l.Prime] : Continuous (cycBar ℚ Ω l) := by sorry

alias «GlobalTheory».«Ord2».«DualCont».«cyc_cont'» := P2M_GlobalTheory_Ord2_DualCont_cyc_cont__5bbaef2015fd
