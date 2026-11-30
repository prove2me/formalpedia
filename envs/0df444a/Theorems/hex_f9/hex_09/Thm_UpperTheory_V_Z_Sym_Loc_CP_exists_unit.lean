-- Prove2me | Theorems.hex_f9.hex_09.Thm_UpperTheory_V_Z_Sym_Loc_CP_exists_unit
-- name    : UpperTheory.V.Z.Sym.Loc.CP.exists_unit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:26:11.337154+00:00
-- url     : https://prove2.me/theorems/f9097388-7ace-550c-bb4b-d81cf7ac8e52
-- title:
--   CP: exists unit
-- statement:
--   The CP construction uses the exists unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/LatticeFrames/ExistsFrame.lean#L27-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/LatticeFrames/ExistsFrame.lean#L27-L64

import Definitions.hex_47.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_EvenOfNorm
import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open IsLocalRing
variable {O K V : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ : K}
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] {B : V →ₗ[K] V →ₗ[K] K} {S : Submodule O V}

theorem UpperTheory.V.Z.Sym.Loc.CP.exists_unit (L : IsLoc O Δ) (hB : ∀ x y, B x y = B y x) (hf : S.FG) (hd : ∀ y, y ∈ S ↔ ∀ x ∈ S, B x y ∈ (algebraMap O K).range)
    (P : V →ₗ[K] V) (hP : ∀ x ∈ S, P x ∈ S) (hPP : ∀ x, P (P x) = P x) (hadj : ∀ x y, B x (P y) = B (P x) (P y)) (h0 : P ≠ 0) :
    ∃ v ∈ S, P v = v ∧ ∃ u : Oˣ, B v v = algebraMap O K u := by sorry
