-- Prove2me | Theorems.hex_e8.hex_b2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SemisimplificationConstituents_blockSum_apply
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents.blockSum_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:38:49.912052+00:00
-- url     : https://prove2.me/theorems/e8b23473-9ebb-4fef-8dd6-c1f6b40f375a
-- title:
--   Semisimplification Constituents: block Sum apply
-- statement:
--   The Semisimplification Constituents construction uses the block Sum apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/SemisimplificationConstituents.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/SemisimplificationConstituents.lean#L35-L40

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_cf.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SemisimplificationConstituents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
variable {k : Type} [Field k] {Γ : Type} [Group Γ]

theorem GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents.blockSum_apply {r t : ℕ} (ρ : Γ →* Matrix (Fin r) (Fin r) k) (χ : Fin t → (Γ →* kˣ)) (g : Γ)
    (u : (Fin r → k) × (Fin t → k)) :
    blockSum ρ χ g u = ((ρ g).mulVec u.1, fun c => ((χ c g : kˣ) : k) * u.2 c) := by sorry
