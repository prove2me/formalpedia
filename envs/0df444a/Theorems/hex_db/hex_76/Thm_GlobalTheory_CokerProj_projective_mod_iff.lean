-- Prove2me | Theorems.hex_db.hex_76.Thm_GlobalTheory_CokerProj_projective_mod_iff
-- name    : GlobalTheory.CokerProj.projective_mod_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:58:59.836558+00:00
-- url     : https://prove2.me/theorems/db762b1e-00bb-5ee5-ad15-c044a4dedfc1
-- title:
--   Coker Proj: projective mod iff
-- statement:
--   The Coker Proj construction uses the projective mod iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveBaseChangeIff.lean#L77-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveBaseChangeIff.lean#L77-L105

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_0e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBaseChangeIff
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.CokerProj

theorem GlobalTheory.CokerProj.projective_mod_iff (A : Type) [CommRing A] (m r : ℕ)
    (R : Matrix (Fin m) (Fin r) A) (a : A) :
    Module.Projective (A ⧸ Ideal.span {a}) ((A ⧸ Ideal.span {a}) ⊗[A]
        ((Fin m → A) ⧸ LinearMap.range (Matrix.mulVecLin R))) ↔
      ∃ (W : Matrix (Fin r) (Fin m) A) (Z : Matrix (Fin m) (Fin r) A),
        R * W * R = R + a • Z := by sorry
