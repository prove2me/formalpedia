-- Prove2me | Theorems.hex_fc.hex_6a.Thm_UpperTheory_relIndex_stabilizer_order_level_zero
-- name    : UpperTheory.relIndex_stabilizer_order_level_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:43:10.451118+00:00
-- url     : https://prove2.me/theorems/fc6abe01-5f27-53c9-b90e-3cac8deedab8
-- title:
--   Upper Theory: rel Index stabilizer order level zero
-- statement:
--   The Upper Theory construction uses the rel Index stabilizer order level zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/RelIndexStabilizerOrderLevelZero.lean#L5-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/RelIndexStabilizerOrderLevelZero.lean#L5-L16

import Definitions.hex_3f.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_Cond
import Definitions.hex_84.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_RelIndexStabilizerOrderLevelZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PK

theorem UpperTheory.relIndex_stabilizer_order_level_zero :
    ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] (Δ τ : K), IsLoc O Δ → τ ^ 2 - 4 ≠ 0 → ∀ (π : O) (n : ℕ) (e : Oˣ) (h : O) (x : Etau K τ), Cond π n e h x → (Hu O (yy π 0 x)).relIndex (Gu O τ) = 1 := by sorry
