-- Prove2me | Theorems.hex_f7.hex_85.Thm_GlobalTheory_OmegaGlobal_dualApp_top_bijective
-- name    : GlobalTheory.OmegaGlobal.dualApp_top_bijective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:53:11.035162+00:00
-- url     : https://prove2.me/theorems/f7852ad8-a540-54f4-b19e-c430615fbbe6
-- title:
--   Omega Global: dual App top bijective
-- statement:
--   The Omega Global construction uses the dual App top bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoToBidualOfLocalFrames.lean#L55-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoToBidualOfLocalFrames.lean#L55-L76

import Mathlib
import Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_5d.hex_0c.Thm_GlobalTheory_SS_Model_le_refl
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace Opposite
  CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.LieVB
open GlobalTheory.VB
open GlobalTheory.Twist (resM resM_self app_resM)
open GlobalTheory.QCoh (appLinear freeModule)
open GlobalTheory GlobalTheory.OmegaGlobal

theorem GlobalTheory.OmegaGlobal.dualApp_top_bijective {O : Type} [CommRing O] (F : (Sp O).Modules) [F.IsQuasicoherent] :
    Function.Bijective fun l : Γ(dual F, ⊤) => dualApp l (le_refl ⊤) := by sorry
