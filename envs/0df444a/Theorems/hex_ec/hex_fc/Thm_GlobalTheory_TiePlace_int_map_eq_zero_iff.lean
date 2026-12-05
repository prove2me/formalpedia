-- Prove2me | Theorems.hex_ec.hex_fc.Thm_GlobalTheory_TiePlace_int_map_eq_zero_iff
-- name    : GlobalTheory.TiePlace.int_map_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:15:35.990906+00:00
-- url     : https://prove2.me/theorems/ecfcb525-a6d4-5edd-867f-e5ad6d97f356
-- title:
--   Tie Place: int map eq zero iff
-- statement:
--   The Tie Place construction uses the int map eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIdentificationPlaceEqInducedRealPlace.lean#L137-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIdentificationPlaceEqInducedRealPlace.lean#L137-L140

import Mathlib
import Definitions.hex_c6.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieIwLevTieOf
import Definitions.hex_c1.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_FullTiedCBase
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_2f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdentificationPlaceEqInducedRealPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G NumberField IsDedekindDomain Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.factResChar Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TiePlace

theorem GlobalTheory.TiePlace.int_map_eq_zero_iff {F E L : Type} [Field F] [Field E] [Field L] (g : F →+* E) (f : E →+* L)
    (x : 𝓞 F) : f (g (x : F)) = 0 ↔ x = 0 := by sorry
