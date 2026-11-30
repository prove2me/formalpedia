-- Prove2me | Theorems.hex_fe.hex_7b.Thm_P2M_GlobalTheory_UnitLemma_ProdId_eta_gram__e2c1267e7749
-- name    : P2M_GlobalTheory_UnitLemma_ProdId_eta_gram__e2c1267e7749
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:15:24.404199+00:00
-- url     : https://prove2.me/theorems/fe7b9157-cdac-5271-a47d-b12fee059ab6
-- title:
--   P2 M Global Theory Unit Lemma Prod Id eta gram  e2c1267e7749: P2 M Global Theory Unit Lemma Prod Id eta gram  e2c1267e7749
-- statement:
--   The P2 M Global Theory Unit Lemma Prod Id eta gram  e2c1267e7749 construction uses the P2 M Global Theory Unit Lemma Prod Id eta gram  e2c1267e7749 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvolutiveAlgIdentityProdOfUnitResultant.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvolutiveAlgIdentityProdOfUnitResultant.lean#L63-L69

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_6c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaSelfAdjointLieOfCountLimitDescent
import Definitions.hex_35.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GramDetEqNormMulGramDetOne
import Definitions.hex_47.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesOfSeparableCharPolyStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_91.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountProdOfIdempotentSeparableStatement
import Definitions.hex_7d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgIdentityProdOfUnitResultant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.ProdId
open GlobalTheory.UnitLemma Polynomial GlobalTheory.UnitLemma.Orbit
variable {K : UQ}

theorem P2M_GlobalTheory_UnitLemma_ProdId_eta_gram__e2c1267e7749 (B : InvAlg K) (x : B.A) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K.E B.A) :
    K.eta (Matrix.of fun i j => B.herm x (b i) (b j)).det = K.eta (B.gramDet x) := by sorry

alias «GlobalTheory».«UnitLemma».«ProdId».«eta_gram'» := P2M_GlobalTheory_UnitLemma_ProdId_eta_gram__e2c1267e7749
