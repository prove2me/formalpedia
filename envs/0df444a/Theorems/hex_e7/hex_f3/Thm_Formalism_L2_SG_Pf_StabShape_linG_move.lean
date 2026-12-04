-- Prove2me | Theorems.hex_e7.hex_f3.Thm_Formalism_L2_SG_Pf_StabShape_linG_move
-- name    : Formalism.L2.SG.Pf.StabShape.linG_move
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:39:50.126898+00:00
-- url     : https://prove2.me/theorems/e7f33f70-44dd-5b0b-a789-04c0b301a354
-- title:
--   Stab Shape: lin G move
-- statement:
--   The Stab Shape construction uses the lin G move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabLoc.lean#L103-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabLoc.lean#L103-L125

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabShape
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
variable {E F K : Type*} [Field E] [Field F] [CommRing K] [Algebra F K] {r : ℕ}

theorem Formalism.L2.SG.Pf.StabShape.linG_move (e : K ≃ₐ[F] F × F) (cj : K →+* K) (he : ∀ x, e (cj x) = (e x).swap) (ι : E →+* K)
    (Dd : Fin (r + 1) → K) (hx : ∀ i, (e (Dd i)).1 ≠ 0) (hy : ∀ i, (e (Dd i)).2 ≠ 0) (q : F) (hq : q ≠ 0)
    (a b Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    linG e q (zLoc ι cj Dd (ZhatOM (a * ZhatOM Z * b))) = lG e ι Dd a b * linG e q (zLoc ι cj Dd Z) * ρG e ι Dd a b := by sorry
