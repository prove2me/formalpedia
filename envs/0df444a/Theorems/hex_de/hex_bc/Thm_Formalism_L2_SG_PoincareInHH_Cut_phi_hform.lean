-- Prove2me | Theorems.hex_de.hex_bc.Thm_Formalism_L2_SG_PoincareInHH_Cut_phi_hform
-- name    : Formalism.L2.SG.PoincareInHH.Cut.phi_hform
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:21:56.728066+00:00
-- url     : https://prove2.me/theorems/debc7f55-ab6b-4704-a68b-e5363af75258
-- title:
--   Cut: phi hform
-- statement:
--   The Cut construction uses the phi hform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHDef.lean#L204-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHDef.lean#L204-L222

import Mathlib
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace ComplexConjugate
open Matrix Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.PoincareInHH.Cut.phi_hform (I : AutInst) (v : InfinitePlace I.F) (x y : Fin I.n → I.E) :
    I.φ v (Formalism.UG.hform (starRingEnd I.E) I.J x y) = hJ (I.ε v) (rv I v x) (rv I v y) := by sorry
