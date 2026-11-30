-- Prove2me | Theorems.hex_eb.hex_e0.Thm_UpperTheory_V_Z_Sym_Loc_cint_relIndex_ne_zero
-- name    : UpperTheory.V.Z.Sym.Loc.cint_relIndex_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:21:06.151757+00:00
-- url     : https://prove2.me/theorems/ebe04d65-4ecb-5235-a0df-e00f9aaf250c
-- title:
--   Loc: cint rel Index ne zero
-- statement:
--   The Loc construction uses the cint rel Index ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/CintIdx.lean#L127-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/CintIdx.lean#L127-L192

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

theorem UpperTheory.V.Z.Sym.Loc.cint_relIndex_ne_zero (h : IsLoc O Δ) (hτ : τ ^ 2 - 4 ≠ 0) {m : O} (hm : m ≠ 0)
    (H : Subgroup (Etau K τ)ˣ)
    (hH : ∀ z ∈ Cint O τ, ∀ r : Etau K τ, IsIntegral O r → quo z = 1 + algebraMap O K m • r → z ∈ H) :
    H.relIndex (Cint O τ) ≠ 0 := by sorry
