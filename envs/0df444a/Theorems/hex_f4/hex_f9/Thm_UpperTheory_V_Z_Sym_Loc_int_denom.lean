-- Prove2me | Theorems.hex_f4.hex_f9.Thm_UpperTheory_V_Z_Sym_Loc_int_denom
-- name    : UpperTheory.V.Z.Sym.Loc.int_denom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:21:07.378133+00:00
-- url     : https://prove2.me/theorems/f4f94232-22cc-5510-8756-b83d9eab4c9d
-- title:
--   Loc: int denom
-- statement:
--   The Loc construction uses the int denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/CintIdx.lean#L46-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/CintIdx.lean#L46-L111

import Definitions.hex_1b.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_NormOneIsCoboundaryUnramifiedQuadratic
import Definitions.hex_c7.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_CintIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}

theorem UpperTheory.V.Z.Sym.Loc.int_denom (h : IsLoc O Δ) (hτ : τ ^ 2 - 4 ≠ 0) :
    ∃ c : O, c ≠ 0 ∧ ∀ x : Etau K τ, IsIntegral O x →
      ∃ a b : O, algebraMap O K c * x.re = algebraMap O K a ∧ algebraMap O K c * x.im = algebraMap O K b := by sorry
