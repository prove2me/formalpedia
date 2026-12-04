-- Prove2me | Theorems.hex_dd.hex_f4.Thm_Formalism_L2_SG_Pf_FinLeviPf_Hm_e
-- name    : Formalism.L2.SG.Pf.FinLeviPf.Hm_e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:26:08.017154+00:00
-- url     : https://prove2.me/theorems/ddf4db33-7ca2-5f44-9208-9852a27d6ddc
-- title:
--   Fin Levi Pf: Hm e
-- statement:
--   The Fin Levi Pf construction uses the Hm e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/FinLevi.lean#L461-L462
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/FinLevi.lean#L461-L462

import Mathlib
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Definitions.hex_b3.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_FinLevi
import Theorems.hex_cd.hex_51.Thm_Formalism_L2_SG_Pf_Level_Hm_e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut
open scoped TensorProduct
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinLeviPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf
variable {D : D7} {X : HidaSetting D} {u : D.what₂.Word}
variable {G G' : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)}

theorem Formalism.L2.SG.Pf.FinLeviPf.Hm_e (a : Fin D.R.rS) : Hm X u G *ᵥ eA X a = eA X a := by sorry
