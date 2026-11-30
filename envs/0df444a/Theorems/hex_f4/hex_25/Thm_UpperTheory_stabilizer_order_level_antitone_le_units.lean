-- Prove2me | Theorems.hex_f4.hex_25.Thm_UpperTheory_stabilizer_order_level_antitone_le_units
-- name    : UpperTheory.stabilizer_order_level_antitone_le_units
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:43:11.0666+00:00
-- url     : https://prove2.me/theorems/f4255986-493d-545a-9d93-7cdde829d5c1
-- title:
--   Upper Theory: stabilizer order level antitone le units
-- statement:
--   The Upper Theory construction uses the stabilizer order level antitone le units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/StabilizerOrderLevelAntitoneLeUnits.lean#L66-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/StabilizerOrderLevelAntitoneLeUnits.lean#L66-L76

import Definitions.hex_3f.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_Cond
import Definitions.hex_a6.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_StabilizerOrderLevelAntitoneLeUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PK

theorem UpperTheory.stabilizer_order_level_antitone_le_units :
    ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] (Δ τ : K), IsLoc O Δ → τ ^ 2 - 4 ≠ 0 → ∀ (π : O) (n : ℕ) (e : Oˣ) (h : O) (x : Etau K τ), Cond π n e h x → ∀ m : ℕ, Hu O (yy π (m + 1) x) ≤ Hu O (yy π m x) ∧ Hu O (yy π m x) ≤ Gu O τ := by sorry
