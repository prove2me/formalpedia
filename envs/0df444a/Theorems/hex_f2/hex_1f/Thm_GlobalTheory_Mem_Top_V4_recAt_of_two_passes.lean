-- Prove2me | Theorems.hex_f2.hex_1f.Thm_GlobalTheory_Mem_Top_V4_recAt_of_two_passes
-- name    : GlobalTheory.Mem.Top.V4.recAt_of_two_passes
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:14:25.875826+00:00
-- url     : https://prove2.me/theorems/f21feee8-bb31-5df3-92bd-9ae1d326d944
-- title:
--   V4: rec At of two passes
-- statement:
--   The V4 construction uses the rec At of two passes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RecAtOfTwoPasses.lean#L75-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RecAtOfTwoPasses.lean#L75-L108

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_e4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateEmbApply
import Definitions.hex_33.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagSpacesOfCh
import Definitions.hex_9c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpreadLamOfLe
import Definitions.hex_52.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLayerParametersOkStatement
import Definitions.hex_59.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RecAtOfTwoPasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.V4
open TwoPass

theorem GlobalTheory.Mem.Top.V4.recAt_of_two_passes : StandardLattice.SiegelMassRatioCM → (∀ D : D7, Formalism.L2.Theta.VolTieG D → StandardLattice.VolumeEqMass₂ D) →
    ∀ (KP : ∀ B : Base, Fr B.toPre → Prop) (Q Q' : V4.Slot), V4.KsCond KP → V4.ExTrue KP Q → V4.Export Q → V4.Retwist Q Q' →
      RecAt (fun D Y => V4.FromCore Q' D Y ∧ DQ.TupUsedAt D ∧ DQ.TwAllAt D Y.nch Y.xd ∧ DQ.MtStableAt D) := by sorry
