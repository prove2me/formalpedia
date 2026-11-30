-- Prove2me | Theorems.hex_fe.hex_db.Thm_P2M_GroundTheory_Heights__Heights_evalAt_smul_010aa6ebac41
-- name    : P2M_GroundTheory_Heights__Heights_evalAt_smul_010aa6ebac41
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:41:37.156429+00:00
-- url     : https://prove2.me/theorems/fedb3bee-26b1-49b9-b0d9-dac4bc0953bb
-- title:
--   P2 M Ground Theory Heights  Heights eval At smul 010aa6ebac41: P2 M Ground Theory Heights  Heights eval At smul 010aa6ebac41
-- statement:
--   The P2 M Ground Theory Heights  Heights eval At smul 010aa6ebac41 construction uses the P2 M Ground Theory Heights  Heights eval At smul 010aa6ebac41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean#L67-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean#L67-L77

import Mathlib
import Definitions.hex_fb.hex_4b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjSpace
import Definitions.hex_44.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ProjTopology
import Definitions.hex_48.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
noncomputable section
variable {N : ℕ}
variable {A : Type*} [CommRing A]

theorem P2M_GroundTheory_Heights__Heights_evalAt_smul_010aa6ebac41 (ρ : A →+* ℂ) {f : MvPolynomial (Fin (N + 1)) A} {d : ℕ}
    (hf : f.IsHomogeneous d) (c : ℂ) (w : Fin (N + 1) → ℂ) :
    evalAt ρ (c • w) f = c ^ d * evalAt ρ w f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«evalAt_smul» := P2M_GroundTheory_Heights__Heights_evalAt_smul_010aa6ebac41
