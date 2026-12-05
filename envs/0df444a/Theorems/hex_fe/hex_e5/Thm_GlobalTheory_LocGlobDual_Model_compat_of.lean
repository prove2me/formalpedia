-- Prove2me | Theorems.hex_fe.hex_e5.Thm_GlobalTheory_LocGlobDual_Model_compat_of
-- name    : GlobalTheory.LocGlobDual.Model.compat_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:20:12.917704+00:00
-- url     : https://prove2.me/theorems/fee50483-b77a-5d75-b631-cb05da845c50
-- title:
--   Model: compat of
-- statement:
--   The Model construction uses the compat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/DualIsConjOfIsCsd.lean#L128-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/DualIsConjOfIsCsd.lean#L128-L129

import Mathlib
import Definitions.hex_60.hex_24.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__CaraianiLocalGlobalDual_a8c68f830737d6c3
import Definitions.hex_d8.hex_d9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GelfandKazhdanDual_95b1c2ca7179b087
import Definitions.hex_ee.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__NotCompatCyc_f43d8d53c697238b
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedPairLineIff
import Definitions.hex_79.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DualIsConjOfIsCsd_cc7e0bf2c57fe70a
import Theorems.hex_4e.hex_be.Thm_GlobalTheory_LocGlobAll_Model_compat_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.LocGlobAll.Model
open GlobalTheory GlobalTheory.LocGlobDual GlobalTheory.LocGlobDual.Model
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}
variable (Ω : Type) [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ)

theorem GlobalTheory.LocGlobDual.Model.compat_of (H : GlobalTheory.Published.CaraianiLocalGlobalDual) (ha : 2 ≤ a) (π : CuspSub L a) (hc : DualIsConj π)
    (hcoh : GKCoh.IsCohomological π) : ∃ R, Compat Ω ι π R := by sorry
