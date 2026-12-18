-- Prove2me | Theorems.hex_f6.hex_ed.Thm_GlobalTheory_TwV_Xc_inFr_stdG_homRe
-- name    : GlobalTheory.TwV.Xc.inFr_stdG_homRe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:44:09.358156+00:00
-- url     : https://prove2.me/theorems/f6edf8b3-0414-505d-98b8-2aedb2897c02
-- title:
--   Xc: in Fr std G hom Re
-- statement:
--   The Xc construction uses the in Fr std G hom Re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MovedDatumMovedLatticeTuple.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MovedDatumMovedLatticeTuple.lean#L21-L34

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_64.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MovedDatumPairEqAdelicDatumTwoPointsStatement
import Definitions.hex_79.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleChartEqOfSameComponentStatement
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteSystemRanksEqDatumRanks
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetUnitaryAdelicPointGramStepNormOne
import Definitions.hex_f3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmpFamMemFunMod
import Definitions.hex_80.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MovedDatumMovedLatticeTuple
import Theorems.hex_c0.hex_aa.Thm_Formalism_L2_G_stdG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc

theorem GlobalTheory.TwV.Xc.inFr_stdG_homRe {D : D7} {a b N N' : ℕ} (hr : a = N) (hr' : b = N') (J : Matrix (Fin N) (Fin N) D.host.E)
    (J' : Matrix (Fin N') (Fin N') D.host.E) (g : GL (Fin N) D.host.E) (x : Formalism.L2.Col.HomE D.host.E a b) :
    Formalism.L2.Col.inFr (stdG (D.sp.cm.sig : D.host.E →+* D.host.E) J g) (stdG (D.sp.cm.sig : D.host.E →+* D.host.E) J' 1) (homRe hr hr' x) =
      homRe hr hr' (x ∘ₗ Matrix.toLin' (eMat hr (D.sp.cm.sig : D.host.E →+* D.host.E) J g)) := by sorry
