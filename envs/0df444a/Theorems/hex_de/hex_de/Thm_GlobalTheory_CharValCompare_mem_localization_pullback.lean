-- Prove2me | Theorems.hex_de.hex_de.Thm_GlobalTheory_CharValCompare_mem_localization_pullback
-- name    : GlobalTheory.CharValCompare.mem_localization_pullback
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:04:07.524704+00:00
-- url     : https://prove2.me/theorems/dede367d-1506-5ec4-a669-6565ca8bbeb2
-- title:
--   Char Val Compare: mem localization pullback
-- statement:
--   The Char Val Compare construction uses the mem localization pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormOneDetIdealTransportedLattice.lean#L73-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormOneDetIdealTransportedLattice.lean#L73-L86

import Mathlib
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke
variable {E E' : Type} [Field E] [Field E'] (e : E ≃+* E')

theorem GlobalTheory.CharValCompare.mem_localization_pullback (P : HeightOneSpectrum (𝓞 E)) (I : Submodule (𝓞 E') E') (x : E) :
    x ∈ localization₂ P.asIdeal (pull e I) ↔ e x ∈ localization₂ (pushP e P).asIdeal I := by sorry
