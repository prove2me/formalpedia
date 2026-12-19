-- Prove2me | Theorems.hex_e2.hex_6f.Thm_UpperTheory_Lit_Dz_genA_free
-- name    : UpperTheory.Lit.Dz.genA_free
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:49:18.226328+00:00
-- url     : https://prove2.me/theorems/e26f7ecd-e38d-5553-b5f9-259c9e801da2
-- title:
--   Dz: gen A free
-- statement:
--   The Dz construction uses the gen A free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/DzNarrow.lean#L12-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/DzNarrow.lean#L12-L31

import Definitions.hex_8d.hex_57.Def_Development_DiscreteGroups_GlobalIrreducibility_NarrowBigHolds
import Definitions.hex_bc.hex_eb.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_MultiIrr
import Definitions.hex_a3.hex_5d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_DzNarrow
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
open NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands Matrix DiscreteGroups.sglob.DzType
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Dz
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.Lit.Dz.genA_free (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (m : ℕ) :
    (psOne k m).IsIrreducible ∧ IsSpherical (psOne k m) ∧ HasCentralChar (psOne k m) 1 := by sorry
