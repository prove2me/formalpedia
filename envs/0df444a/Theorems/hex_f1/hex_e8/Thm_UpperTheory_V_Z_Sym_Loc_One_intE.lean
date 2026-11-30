-- Prove2me | Theorems.hex_f1.hex_e8.Thm_UpperTheory_V_Z_Sym_Loc_One_intE
-- name    : UpperTheory.V.Z.Sym.Loc.One.intE
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:22:35.791694+00:00
-- url     : https://prove2.me/theorems/f1e8a516-16a0-532e-a324-f58718e97d01
-- title:
--   One: int E
-- statement:
--   The One construction uses the int E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/SplitUnitElements/IntE.lean#L5-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/SplitUnitElements/IntE.lean#L5-L37

import Definitions.hex_c7.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_CintIdx
import Definitions.hex_ea.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_SplitUnitElements_IntE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra Matrix UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc

theorem UpperTheory.V.Z.Sym.Loc.One.intE :
    ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] (Δ τ : K), IsLoc O Δ →
        (∃ u : Oˣ, algebraMap O K u = τ ^ 2 - 4) → τ ∈ (algebraMap O K).range ∧ (∃ u : Oˣ, algebraMap O K u = 2 - τ) ∧ (∃ u : Oˣ, algebraMap O K u = 2 + τ) ∧
        ∀ x : Etau K τ, IsIntegral O x ↔ x.re ∈ (algebraMap O K).range ∧ x.im ∈ (algebraMap O K).range := by sorry
