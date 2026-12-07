-- Prove2me | Theorems.hex_f2.hex_2a.Thm_P2M_GlobalTheory_T_desc_eq_X_pow_smul_nabla_pow__7cc17f20daa3
-- name    : P2M_GlobalTheory_T_desc_eq_X_pow_smul_nabla_pow__7cc17f20daa3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:15:55.373516+00:00
-- url     : https://prove2.me/theorems/f22abccf-4c91-5512-891a-0e36376b765e
-- title:
--   P2 M Global Theory T desc eq X pow smul nabla pow  7cc17f20daa3: P2 M Global Theory T desc eq X pow smul nabla pow  7cc17f20daa3
-- statement:
--   The P2 M Global Theory T desc eq X pow smul nabla pow  7cc17f20daa3 construction uses the P2 M Global Theory T desc eq X pow smul nabla pow  7cc17f20daa3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DescEqXPowSmulNablaPowStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DescEqXPowSmulNablaPowStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ee.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DescEqXPowSmulNablaPow
import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_f3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DescEqXPowSmulNablaPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal Matrix
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_desc_eq_X_pow_smul_nabla_pow__7cc17f20daa3 : ∀ {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {P : PhiMod O K l e a ι} (C : Conn P) (k : ℕ) (v : Vec K a ι), C.desc k v = (X : K⟦X⟧) ^ k • (C.nabla ^ k) v := by sorry

alias «GlobalTheory».«T».«desc_eq_X_pow_smul_nabla_pow'» := P2M_GlobalTheory_T_desc_eq_X_pow_smul_nabla_pow__7cc17f20daa3
