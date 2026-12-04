-- Prove2me | Theorems.hex_f8.hex_db.Thm_DiscreteGroups_sglob_DzRed_unipRadical_le_unipB
-- name    : DiscreteGroups.sglob.DzRed.unipRadical_le_unipB
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:29:50.150006+00:00
-- url     : https://prove2.me/theorems/f8dbf29c-6c56-515a-8335-3f91b94bfc80
-- title:
--   Dz Red: unip Radical le unip B
-- statement:
--   The Dz Red construction uses the unip Radical le unip B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ValUniformizerPowLt.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ValUniformizerPowLt.lean#L18-L28

import Mathlib
import Definitions.hex_15.hex_a3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedSupp
import Definitions.hex_75.hex_0e.Def_Development_DiscreteGroups_GlobalIrreducibility_ValUniformizerPowLt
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

theorem DiscreteGroups.sglob.DzRed.unipRadical_le_unipB {F : Type} [Field F] {n a : ℕ} {u : GL (Fin n) F}
    (hu : u ∈ GlobalTheory.FiniteGL.unipRadical F (GlobalTheory.FiniteGL.twoBlocks n a)) : u ∈ unipB F (Fin n) := by sorry
