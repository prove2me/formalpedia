-- Prove2me | Theorems.hex_e7.hex_bf.Thm_Formalism_L2_SG_Pf_LocUnramP_prime_of_irr
-- name    : Formalism.L2.SG.Pf.LocUnramP.prime_of_irr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:46:04.651924+00:00
-- url     : https://prove2.me/theorems/e7bf389d-fdb2-5fa2-bc45-b1696bc036b5
-- title:
--   Loc Unram P: prime of irr
-- statement:
--   The Loc Unram P construction uses the prime of irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocUnram.lean#L381-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocUnram.lean#L381-L386

import Mathlib
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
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
set_option synthInstance.maxHeartbeats 400000

theorem Formalism.L2.SG.Pf.LocUnramP.prime_of_irr (ϖ : 𝒪[(D.s.atP p).Fp]) (h : Irreducible ϖ) : Prime ϖ := by sorry
