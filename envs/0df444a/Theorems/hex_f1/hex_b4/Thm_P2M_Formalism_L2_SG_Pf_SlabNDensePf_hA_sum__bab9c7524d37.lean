-- Prove2me | Theorems.hex_f1.hex_b4.Thm_P2M_Formalism_L2_SG_Pf_SlabNDensePf_hA_sum__bab9c7524d37
-- name    : P2M_Formalism_L2_SG_Pf_SlabNDensePf_hA_sum__bab9c7524d37
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:27:44.7334+00:00
-- url     : https://prove2.me/theorems/f1b44829-4b42-5ecf-8eb3-5c3258d8cc72
-- title:
--   P2 M Formalism L2 SG Pf Slab NDense Pf h A sum  bab9c7524d37: P2 M Formalism L2 SG Pf Slab NDense Pf h A sum  bab9c7524d37
-- statement:
--   The P2 M Formalism L2 SG Pf Slab NDense Pf h A sum  bab9c7524d37 construction uses the P2 M Formalism L2 SG Pf Slab NDense Pf h A sum  bab9c7524d37 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/AdelicHermitianHyperbolicEAnisotropicEqZero.lean#L32-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/AdelicHermitianHyperbolicEAnisotropicEqZero.lean#L32-L42

import Mathlib
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseFin
import Definitions.hex_25.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdelicHermitianHyperbolicEAnisotropicEqZero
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
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabNDensePf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip Formalism.L2.SG.Pf.UnipB PIW.AdelClassFin
attribute [local instance] starRA
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem P2M_Formalism_L2_SG_Pf_SlabNDensePf_hA_sum__bab9c7524d37 (x : VA X.B.I) (s : Finset (Kap X)) (c : Kap X → RA X) (v : Kap X → VA X.B.I) :
    hA X.B.I x (∑ k ∈ s, c k • v k) = ∑ k ∈ s, c k * hA X.B.I x (v k) := by sorry

alias «Formalism».«L2».«SG».«Pf».«SlabNDensePf».«hA_sum'» := P2M_Formalism_L2_SG_Pf_SlabNDensePf_hA_sum__bab9c7524d37
