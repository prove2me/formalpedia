-- Prove2me | Theorems.hex_f3.hex_ee.Thm_DiscreteGroups_sglob_DzRed_superDiag_conj
-- name    : DiscreteGroups.sglob.DzRed.superDiag_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:08:56.827141+00:00
-- url     : https://prove2.me/theorems/f3ee4ef9-9a12-5373-8363-f1165a3d21df
-- title:
--   Dz Red: super Diag conj
-- statement:
--   The Dz Red construction uses the super Diag conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedSupp.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedSupp.lean#L33-L38

import Mathlib
import Definitions.hex_9d.hex_15.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsOfMemKOne
import Definitions.hex_5d.hex_09.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcFin
import Definitions.hex_49.hex_7f.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcIso
import Definitions.hex_01.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsGenericDetRepTwo_461173a5118a9903
import Definitions.hex_15.hex_a3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedSupp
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
variable {F : Type} [Field F] {n : ℕ}

theorem DiscreteGroups.sglob.DzRed.superDiag_conj (δ : Fin n → Fˣ) (u : GL (Fin n) F) :
    superDiag (Iwasawa.diagGL F n δ * u * (Iwasawa.diagGL F n δ)⁻¹) =
      ∑ a : Fin n, ∑ b : Fin n with b.val = a.val + 1,
        (δ a : F) * (u : Matrix (Fin n) (Fin n) F) a b * (δ b : F)⁻¹ := by sorry
