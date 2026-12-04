-- Prove2me | Theorems.hex_e4.hex_98.Thm_P2M_Formalism_L2_SG_Pf_UnipB_Bv__mulVec_supp_6e4973db0b8d
-- name    : P2M_Formalism_L2_SG_Pf_UnipB_Bv__mulVec_supp_6e4973db0b8d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T12:47:18.009809+00:00
-- url     : https://prove2.me/theorems/e498ff78-6275-5040-bcfa-6190528501c6
-- title:
--   P2 M Formalism L2 SG Pf Unip B Bv  mul Vec supp 6e4973db0b8d: P2 M Formalism L2 SG Pf Unip B Bv  mul Vec supp 6e4973db0b8d
-- statement:
--   The P2 M Formalism L2 SG Pf Unip B Bv  mul Vec supp 6e4973db0b8d construction uses the P2 M Formalism L2 SG Pf Unip B Bv  mul Vec supp 6e4973db0b8d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipReal.lean#L35-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipReal.lean#L35-L48

import Mathlib
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
import Definitions.hex_8d.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipReal
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (v : InfinitePlace X.B.I.F)

theorem P2M_Formalism_L2_SG_Pf_UnipB_Bv__mulVec_supp_6e4973db0b8d (S : Set (Fin D.R.rS)) {y : Fin X.B.I.n → ℂ}
    (hy : y ∈ Submodule.span ℂ ((fun b => rv X.B.I v (X.eR b)) '' S)) :
    ∀ k, k ∉ Sum.inl '' S → (Bv' X v *ᵥ y) k = 0 := by sorry

alias «Formalism».«L2».«SG».«Pf».«UnipB».«Bv'_mulVec_supp» := P2M_Formalism_L2_SG_Pf_UnipB_Bv__mulVec_supp_6e4973db0b8d
