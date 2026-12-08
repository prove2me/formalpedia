-- Prove2me | Theorems.hex_e1.hex_ab.Thm_GlobalTheory_ProjLat_of_tmul_mul_rat
-- name    : GlobalTheory.ProjLat.of_tmul_mul_rat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:06:14.890559+00:00
-- url     : https://prove2.me/theorems/e1ab485d-1706-5f52-9451-b6dfcf4f7436
-- title:
--   Proj Lat: of tmul mul rat
-- statement:
--   The Proj Lat construction uses the of tmul mul rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeGridRowStableWittProjections.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeGridRowStableWittProjections.lean#L23-L27

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_5e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjXPreservesEmbeddingLatticeStatement
import Definitions.hex_fb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjYPreservesEmbeddingLatticeStatement
import Definitions.hex_82.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowStableWittProjections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.ProjLat
variable {D : D7}

theorem GlobalTheory.ProjLat.of_tmul_mul_rat {m n k : ℕ} (x : AF D.host.F) (X : Matrix (Fin m) (Fin n) D.host.E) (M : Matrix (Fin n) (Fin k) D.host.E) :
    HMul.hMul (Matrix.of fun i j => x ⊗ₜ[D.host.F] X i j : Mx D m n) (rat M : Mx D n k) =
      Matrix.of fun i j => x ⊗ₜ[D.host.F] (X * M) i j := by sorry
