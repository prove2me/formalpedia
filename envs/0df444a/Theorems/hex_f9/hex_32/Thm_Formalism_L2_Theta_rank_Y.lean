-- Prove2me | Theorems.hex_f9.hex_32.Thm_Formalism_L2_Theta_rank_Y
-- name    : Formalism.L2.Theta.rank_Y
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:14:52.480819+00:00
-- url     : https://prove2.me/theorems/f9322f17-d322-4543-8278-a828309a9f3d
-- title:
--   Theta: rank Y
-- statement:
--   The Theta construction uses the rank Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasChr.lean#L79-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasChr.lean#L79-L79

import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {χ χ' : (AE D)ˣ →* Circle} {n m : ℕ}
variable {X : ThetaX D}

theorem Formalism.L2.Theta.rank_Y (X : ThetaX D) (i : ℕ) (hi : i ≤ D.R.m) : (D.sp.Y i).rank = D.R.r + i * D.R.t := by sorry
