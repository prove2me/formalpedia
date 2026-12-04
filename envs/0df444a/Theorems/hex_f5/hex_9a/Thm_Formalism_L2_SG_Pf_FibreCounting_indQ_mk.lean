-- Prove2me | Theorems.hex_f5.hex_9a.Thm_Formalism_L2_SG_Pf_FibreCounting_indQ_mk
-- name    : Formalism.L2.SG.Pf.FibreCounting.indQ_mk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T13:04:24.461052+00:00
-- url     : https://prove2.me/theorems/f59a8eaf-153b-5f3f-a051-65186ce16b9c
-- title:
--   Fibre Counting: ind Q mk
-- statement:
--   The Fibre Counting construction uses the ind Q mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/SubMemOfIndQ.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/SubMemOfIndQ.lean#L57-L60

import Mathlib
import Definitions.hex_5a.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FibreCounting
import Definitions.hex_3c.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SubMemOfIndQ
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibreCounting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)

theorem Formalism.L2.SG.Pf.FibreCounting.indQ_mk (c : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hc : c ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT)
    (hfix : ∀ a, c (F0.fvec a) = F0.fvec a) (x : perpS (VS D) F0.X) :
    indQ F0 c hc hfix (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨c x, perp_maps F0 hc hfix _ x.2⟩ := by sorry
