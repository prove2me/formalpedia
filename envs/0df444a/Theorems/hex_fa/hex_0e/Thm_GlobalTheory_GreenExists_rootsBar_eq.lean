-- Prove2me | Theorems.hex_fa.hex_0e.Thm_GlobalTheory_GreenExists_rootsBar_eq
-- name    : GlobalTheory.GreenExists.rootsBar_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:07:29.204124+00:00
-- url     : https://prove2.me/theorems/fa0ecaa7-acdc-5cdb-81dc-49b91e131fa9
-- title:
--   Green Exists: roots Bar eq
-- statement:
--   The Green Exists construction uses the roots Bar eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspidalCharExistsOfGreen.lean#L68-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspidalCharExistsOfGreen.lean#L68-L94

import Mathlib
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_ff.hex_25.Def_Formalism_UnipotentAdelicQuotients_CuspidalCharExists
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_58.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharExistsOfGreen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GreenExists
open Polynomial Formalism.D.Classical Formalism.CyclotomicNorms Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq
variable {g : ℕ} [hg : Fact g.Prime]

theorem GlobalTheory.GreenExists.rootsBar_eq {f : (ZMod g)[X]} (hf : Irreducible f) {z : Fbar g} (hz : aeval z f = 0) :
    rootsBar f = (Finset.range f.natDegree).val.map fun i => z ^ g ^ i := by sorry
