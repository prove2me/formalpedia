-- Prove2me | Theorems.hex_f4.hex_1d.Thm_DiscreteGroups_sglob_DzRed_superDiag_map
-- name    : DiscreteGroups.sglob.DzRed.superDiag_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:10:17.81537+00:00
-- url     : https://prove2.me/theorems/f41d8521-65fd-5e4d-9a31-b462e99e6fa5
-- title:
--   Dz Red: super Diag map
-- statement:
--   The Dz Red construction uses the super Diag map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedLift.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedLift.lean#L21-L24

import Mathlib
import Definitions.hex_2c.hex_2e.Def_Development_DiscreteGroups_GlobalIrreducibility_SuppConst
import Definitions.hex_6d.hex_5f.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedMat
import Definitions.hex_66.hex_57.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedLift
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.GLp GlobalTheory.GLq GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker GroundTheory.Automorphic
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem DiscreteGroups.sglob.DzRed.superDiag_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} (x : GL (Fin n) R) :
    superDiag (Matrix.GeneralLinearGroup.map f x) = f (superDiag x) := by sorry
