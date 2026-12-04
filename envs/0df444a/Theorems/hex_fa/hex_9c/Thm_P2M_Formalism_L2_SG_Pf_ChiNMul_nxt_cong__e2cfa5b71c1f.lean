-- Prove2me | Theorems.hex_fa.hex_9c.Thm_P2M_Formalism_L2_SG_Pf_ChiNMul_nxt_cong__e2cfa5b71c1f
-- name    : P2M_Formalism_L2_SG_Pf_ChiNMul_nxt_cong__e2cfa5b71c1f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T12:46:45.599051+00:00
-- url     : https://prove2.me/theorems/fa9cfbab-6630-5592-bfef-40ba084f851d
-- title:
--   P2 M Formalism L2 SG Pf Chi NMul nxt cong  e2cfa5b71c1f: P2 M Formalism L2 SG Pf Chi NMul nxt cong  e2cfa5b71c1f
-- statement:
--   The P2 M Formalism L2 SG Pf Chi NMul nxt cong  e2cfa5b71c1f construction uses the P2 M Formalism L2 SG Pf Chi NMul nxt cong  e2cfa5b71c1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ChiNMul.lean#L37-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ChiNMul.lean#L37-L45

import Mathlib
import Definitions.hex_05.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormLinks
import Definitions.hex_5c.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ChiNMul
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem P2M_Formalism_L2_SG_Pf_ChiNMul_nxt_cong__e2cfa5b71c1f {y : X.B.I.Gf} (hcy : Formalism.L2.SG.NormCut.NCong X y) (a : Fin D.R.rS) :
    (X.B.I.fmat y - 1) *ᵥ nxt X.e0 X.z0 a ∈ Mo X.B.I X.B.g (X.e0 '' {b | b.1 < a.1 + 1}) := by sorry

alias «Formalism».«L2».«SG».«Pf».«ChiNMul».«nxt_cong'» := P2M_Formalism_L2_SG_Pf_ChiNMul_nxt_cong__e2cfa5b71c1f
