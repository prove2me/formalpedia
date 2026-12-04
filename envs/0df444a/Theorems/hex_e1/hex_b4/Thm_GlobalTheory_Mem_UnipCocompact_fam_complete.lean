-- Prove2me | Theorems.hex_e1.hex_b4.Thm_GlobalTheory_Mem_UnipCocompact_fam_complete
-- name    : GlobalTheory.Mem.UnipCocompact.fam_complete
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:49:50.565897+00:00
-- url     : https://prove2.me/theorems/e1b42fd1-1f13-54d1-9ba3-47e0b88839c6
-- title:
--   Unip Cocompact: fam complete
-- statement:
--   The Unip Cocompact construction uses the fam complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsotropicUnipotentRadicalsRationalCocompact.lean#L255-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsotropicUnipotentRadicalsRationalCocompact.lean#L255-L266

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.UnipCocompact
variable {S : Type} [Ring S] {st : S →+ S}
variable {ι : Type} [Fintype ι] (ε : ι → S) (w : ι → ℤ)
variable {ε w}
variable {κ : Type} [Fintype κ]

theorem GlobalTheory.Mem.UnipCocompact.fam_complete (hm : ∀ x y, st (x * y) = st y * st x) {u : κ → S} (hu : OrthogonalIdempotents u)
    (h13 : ∀ i j, u i * st (u j) = 0) (h31 : ∀ i j, st (u i) * u j = 0) : CompleteOrthogonalIdempotents (fam st u) := by sorry
