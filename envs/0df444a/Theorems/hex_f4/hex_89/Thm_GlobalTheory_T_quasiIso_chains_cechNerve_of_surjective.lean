-- Prove2me | Theorems.hex_f4.hex_89.Thm_GlobalTheory_T_quasiIso_chains_cechNerve_of_surjective
-- name    : GlobalTheory.T.quasiIso_chains_cechNerve_of_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:37:10.551156+00:00
-- url     : https://prove2.me/theorems/f489ddcf-9165-5b75-ab2d-f605abb03276
-- title:
--   T: quasi Iso chains cech Nerve of surjective
-- statement:
--   The T construction uses the quasi Iso chains cech Nerve of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainsCechNerveQuasiIsoOfSurjectiveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainsCechNerveQuasiIsoOfSurjectiveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_bd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsCechNerveQuasiIsoOfSurjective
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsCechNerveQuasiIsoOfSurjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quasiIso_chains_cechNerve_of_surjective : ∀ (R : Type) [CommRing R] {P Q : PSh} (φ : P ⟶ Q), (∀ U, Function.Surjective (φ.app U)) → QuasiIso ((chains R).map (show (Arrow.mk φ).cechNerve ⟶ disc.obj Q from (Arrow.mk φ).augmentedCechNerve.hom)) := by sorry
