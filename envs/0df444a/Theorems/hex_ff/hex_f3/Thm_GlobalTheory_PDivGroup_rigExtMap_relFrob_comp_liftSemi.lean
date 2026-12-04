-- Prove2me | Theorems.hex_ff.hex_f3.Thm_GlobalTheory_PDivGroup_rigExtMap_relFrob_comp_liftSemi
-- name    : GlobalTheory.PDivGroup.rigExtMap_relFrob_comp_liftSemi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:08:41.784411+00:00
-- url     : https://prove2.me/theorems/fff3ff04-51d7-5923-b3f5-d7543946a74c
-- title:
--   PDiv Group: rig Ext Map rel Frob comp lift Semi
-- statement:
--   The PDiv Group construction uses the rig Ext Map rel Frob comp lift Semi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L261-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L261-L266

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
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
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]
variable (h : (p : R) = 0) (G : PDivGroup p R)
variable {G}
variable (G)

theorem GlobalTheory.PDivGroup.rigExtMap_relFrob_comp_liftSemi :
    letI := (frobRing h).toAlgebra
    rigExtMap (relFrob h G) ∘ₗ liftSemi (R := R) (R' := R) (frobProj h G).rig =
      liftSemi (R := R) (R' := R) (absFrob h G).rig := by sorry
