-- Prove2me | Theorems.hex_df.hex_a0.Thm_Formalism_L2_SG_Pf_ScalarFramePf_betaP_symm_mem_X
-- name    : Formalism.L2.SG.Pf.ScalarFramePf.betaP_symm_mem_X
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:30:59.122779+00:00
-- url     : https://prove2.me/theorems/dfa039cb-9d46-53fe-81dc-81e73fe2c446
-- title:
--   Scalar Frame Pf: beta P symm mem X
-- statement:
--   The Scalar Frame Pf construction uses the beta P symm mem X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfB.lean#L182-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfB.lean#L182-L200

import Mathlib
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_2b.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfB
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
variable {D : D7} (Z : LocDat D) (p : PlF D)

theorem Formalism.L2.SG.Pf.ScalarFramePf.betaP_symm_mem_X (β : (VS D).V ≃ₗ[D.host.E] (VS D).V) (u v : Fin (D.R.rS + 1) → (VS D).V)
    (c : Fin (D.R.rS + 1) → (D.s.atP p).Ep) (hc : ∀ a, IsUnit (c a))
    (hmap : ∀ a : Fin D.R.rS, β.symm (v a.castSucc) ∈
      Submodule.span D.host.E (Set.range fun b : Fin D.R.rS => u b.castSucc))
    {x : Vp D p} (hx : x ∈ (locH Z p).X (fun a => c a • baseChange₂ D p (v a))) :
    (betaP p β).symm x ∈ (locH Z p).X (fun a => c a • baseChange₂ D p (u a)) := by sorry
