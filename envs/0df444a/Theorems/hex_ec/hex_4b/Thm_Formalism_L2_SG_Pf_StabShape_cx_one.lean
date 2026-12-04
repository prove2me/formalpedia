-- Prove2me | Theorems.hex_ec.hex_4b.Thm_Formalism_L2_SG_Pf_StabShape_cx_one
-- name    : Formalism.L2.SG.Pf.StabShape.cx_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:27:25.029306+00:00
-- url     : https://prove2.me/theorems/ec4b8008-c4e6-57e4-b753-b4d7ef591e0d
-- title:
--   Stab Shape: cx one
-- statement:
--   The Stab Shape construction uses the cx one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabMul.lean#L167-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabMul.lean#L167-L168

import Mathlib
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabLoc
import Definitions.hex_9a.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabMul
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
open Formalism.L2.SG.PairVal Formalism.L2.SG.CntLocal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)

theorem Formalism.L2.SG.Pf.StabShape.cx_one {F K : Type*} [Field F] [CommRing K] [Algebra F K] {r : ℕ} (e : K ≃ₐ[F] F × F) :
    cx e (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) K) = 1 := by sorry
