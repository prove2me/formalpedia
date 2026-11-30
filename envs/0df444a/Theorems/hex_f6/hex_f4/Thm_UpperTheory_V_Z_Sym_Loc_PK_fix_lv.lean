-- Prove2me | Theorems.hex_f6.hex_f4.Thm_UpperTheory_V_Z_Sym_Loc_PK_fix_lv
-- name    : UpperTheory.V.Z.Sym.Loc.PK.fix_lv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:47:08.010244+00:00
-- url     : https://prove2.me/theorems/f6f44a73-0b0a-5225-a9f0-3d2664cc08d3
-- title:
--   PK: fix lv
-- statement:
--   The PK construction uses the fix lv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/FixedPointCriteria/FixMlIff.lean#L72-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/FixedPointCriteria/FixMlIff.lean#L72-L89

import Definitions.hex_3f.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_Cond
import Definitions.hex_03.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsFixPOrderPowIffLeAndAssocPow
import Definitions.hex_1b.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsUnitSmulOrderOfMemGs
import Definitions.hex_cd.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_OrderLevelInjectiveOfSmulEq
import Definitions.hex_62.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_NcardUnitTranslatesOrderEqRelIndex
import Definitions.hex_cb.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_FixMlIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PK
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {τ : K}
variable [IsDomain O] [IsDiscreteValuationRing O] {Δ : K}

theorem UpperTheory.V.Z.Sym.Loc.PK.fix_lv (L : IsLoc O Δ) (hτ : τ ^ 2 - 4 ≠ 0) {π : O} {n : ℕ} {e : Oˣ} {h : O} {x : Etau K τ}
    (C : Cond π n e h x) (t : K) (r : Kˣ) {u : (Etau K τ)ˣ} (hu : u ∈ Gu O τ) (m : ℕ) :
    IsFixP O τ t (PS.ml (PS.sc τ r * u) (Ord O (yy π m x))) ↔
      m ≤ n ∧ ∃ w : Oˣ, t * (r : K) ^ 2 * algebraMap O K (π ^ m) = algebraMap O K w * algebraMap O K (π ^ n) := by sorry
