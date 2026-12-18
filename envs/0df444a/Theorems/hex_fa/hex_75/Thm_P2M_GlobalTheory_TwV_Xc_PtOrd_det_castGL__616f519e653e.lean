-- Prove2me | Theorems.hex_fa.hex_75.Thm_P2M_GlobalTheory_TwV_Xc_PtOrd_det_castGL__616f519e653e
-- name    : P2M_GlobalTheory_TwV_Xc_PtOrd_det_castGL__616f519e653e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T23:27:21.75348+00:00
-- url     : https://prove2.me/theorems/fa753620-11d0-5cda-a179-67b4b8973f4a
-- title:
--   P2 M Global Theory Tw V Xc Pt Ord det cast GL  616f519e653e: P2 M Global Theory Tw V Xc Pt Ord det cast GL  616f519e653e
-- statement:
--   The P2 M Global Theory Tw V Xc Pt Ord det cast GL  616f519e653e construction uses the P2 M Global Theory Tw V Xc Pt Ord det cast GL  616f519e653e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeTuplePointDetNormOneOrderEqNegLength.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeTuplePointDetNormOneOrderEqNegLength.lean#L21-L24

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_85.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepChartsPlacesFirstFactorEqStepZeroStatement
import Definitions.hex_cb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTuplePointDetNormOneOrderEqNegLength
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
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc GlobalTheory.TwV.Xc.PtOrd

theorem P2M_GlobalTheory_TwV_Xc_PtOrd_det_castGL__616f519e653e {a b : ℕ} (h : a = b) (R : Type) [CommRing R] (g : GL (Fin a) R) :
    ((Matrix.GeneralLinearGroup.det (castGL h R g) : Rˣ) : R) = ((Matrix.GeneralLinearGroup.det g : Rˣ) : R) := by sorry

alias «GlobalTheory».«TwV».«Xc».«PtOrd».«det_castGL'» := P2M_GlobalTheory_TwV_Xc_PtOrd_det_castGL__616f519e653e
