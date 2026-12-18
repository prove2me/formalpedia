-- Prove2me | Theorems.hex_ee.hex_b3.Thm_GlobalTheory_Dieu_hom_eq_zero_of_pow_smul_eq_zero
-- name    : GlobalTheory.Dieu.hom_eq_zero_of_pow_smul_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T02:55:35.44056+00:00
-- url     : https://prove2.me/theorems/eeb35515-85bc-5c78-9db7-3c2bbb4c3bf1
-- title:
--   Dieu: hom eq zero of pow smul eq zero
-- statement:
--   The Dieu construction uses the hom eq zero of pow smul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleGroupExistsFactorThroughIsogeny.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleGroupExistsFactorThroughIsogeny.lean#L11-L19

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_3a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivHomDivisibleByPowOfKillsPowTorsionStatement
import Definitions.hex_26.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupExistsFactorThroughIsogeny
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu WithConv
open GlobalTheory GlobalTheory.Dieu

theorem GlobalTheory.Dieu.hom_eq_zero_of_pow_smul_eq_zero {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k]
    {G H : PDivGroup p k} (m : ℕ) {f : G ⟶ H} (e : (p : ℤ_[p]) ^ m • f = 0) : f = 0 := by sorry
