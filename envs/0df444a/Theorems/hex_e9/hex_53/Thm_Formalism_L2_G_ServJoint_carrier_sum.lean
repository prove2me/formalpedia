-- Prove2me | Theorems.hex_e9.hex_53.Thm_Formalism_L2_G_ServJoint_carrier_sum
-- name    : Formalism.L2.G.ServJoint.carrier_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:15:03.661365+00:00
-- url     : https://prove2.me/theorems/e953f683-fb09-5268-8883-6cd3adf7ce94
-- title:
--   Serv Joint: carrier sum
-- statement:
--   The Serv Joint construction uses the carrier sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/JointServices/Cut.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/JointServices/Cut.lean#L10-L23

import Definitions.hex_d6.hex_3d.Def_Formalism_LocalToGlobal_GroupLattices_JointServices
import Definitions.hex_51.hex_a0.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_Cut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServJoint

theorem Formalism.L2.G.ServJoint.carrier_sum {O : Type} [CommRing O] {φ : O →+* ℂ} {V : Type} [AddCommGroup V] [Module ℂ V] (M : Rows.OLat O φ V)
    {ι : Type} (S : Finset ι) (f : ι → V) (h : ∀ i ∈ S, f i ∈ M.carrier) : ∑ i ∈ S, f i ∈ M.carrier := by sorry
