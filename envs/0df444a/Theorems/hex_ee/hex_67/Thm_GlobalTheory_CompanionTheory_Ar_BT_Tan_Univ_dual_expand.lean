-- Prove2me | Theorems.hex_ee.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_dual_expand
-- name    : GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ.dual_expand
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:37:29.504894+00:00
-- url     : https://prove2.me/theorems/ee67b4da-8c18-53d4-90f4-1539585ae61a
-- title:
--   Univ: dual expand
-- statement:
--   The Univ construction uses the dual expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DualLatticePointUniversal.lean#L190-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DualLatticePointUniversal.lean#L190-L193

import Mathlib
import Definitions.hex_2f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerRingInjective
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_59.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualLatticePointUniversal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.Tan GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.LieEx GlobalTheory.CompanionTheory.Ar.BT.Tan
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {L L' : Type} [AddCommGroup L] [Module R L]
  [AddCommGroup L'] [Module B L'] [Module R L'] [IsScalarTower R B L'] {β : L →ₗ[R] L'}
  {J : Type} [Fintype J] {e : J → L} {w : J → Module.Dual R L}

theorem GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ.dual_expand (he : ∀ y, ∑ k, w k y • e k = y) (f : Module.Dual R L) : ∑ k, f (e k) • w k = f := by sorry
