-- Prove2me | Theorems.hex_f4.hex_7a.Thm_Formalism_L2_SG_Pf_Coef_sUp_conj
-- name    : Formalism.L2.SG.Pf.Coef.sUp_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:06:09.456416+00:00
-- url     : https://prove2.me/theorems/f47a3be8-1dc9-5318-9c67-373db04dff4c
-- title:
--   Coef: s Up conj
-- statement:
--   The Coef construction uses the s Up conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CoefPhaseL.lean#L78-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CoefPhaseL.lean#L78-L87

import Definitions.hex_28.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhase
import Definitions.hex_58.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPh
import Definitions.hex_03.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOrb
import Definitions.hex_cc.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhaseL
import Theorems.hex_2c.hex_97.Thm_Formalism_L2_SG_Pf_LocOrbCut_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.LocOrbSumPf Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [CommRing K] {n : ℕ}

theorem Formalism.L2.SG.Pf.Coef.sUp_conj (A : Matrix (Fin n) (Fin n) K) (d d' : Fin n → K) (c : K)
    (hc : ∀ (j : Fin n) (h : j.val + 1 < n), d' j * d ⟨j.val + 1, h⟩ = c) :
    Formalism.DoubleCosetMeasures.sUp (Matrix.diagonal d' * A * Matrix.diagonal d) = c * Formalism.DoubleCosetMeasures.sUp A := by sorry
