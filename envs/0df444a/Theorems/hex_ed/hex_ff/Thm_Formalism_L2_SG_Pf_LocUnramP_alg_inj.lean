-- Prove2me | Theorems.hex_ed.hex_ff.Thm_Formalism_L2_SG_Pf_LocUnramP_alg_inj
-- name    : Formalism.L2.SG.Pf.LocUnramP.alg_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:45:47.105148+00:00
-- url     : https://prove2.me/theorems/edffaff4-3e1e-53fe-a3e8-1e03567d4629
-- title:
--   Loc Unram P: alg inj
-- statement:
--   The Loc Unram P construction uses the alg inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocUnram.lean#L292-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocUnram.lean#L292-L293

import Mathlib
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)

theorem Formalism.L2.SG.Pf.LocUnramP.alg_inj {a b : (D.s.atP p).Fp}
    (h : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep a = algebraMap (D.s.atP p).Fp (D.s.atP p).Ep b) : a = b := by sorry
