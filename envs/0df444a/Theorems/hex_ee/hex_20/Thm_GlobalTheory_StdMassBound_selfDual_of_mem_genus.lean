-- Prove2me | Theorems.hex_ee.hex_20.Thm_GlobalTheory_StdMassBound_selfDual_of_mem_genus
-- name    : GlobalTheory.StdMassBound.selfDual_of_mem_genus
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:22:22.892269+00:00
-- url     : https://prove2.me/theorems/ee20cb0e-a91c-5544-a199-fda92398f4e1
-- title:
--   Std Mass Bound: self Dual of mem genus
-- statement:
--   The Std Mass Bound construction uses the self Dual of mem genus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianMassUpperBound.lean#L53-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianMassUpperBound.lean#L53-L66

import Mathlib
import Definitions.hex_02.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalDegreeLower
import Definitions.hex_84.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetSelfDualClassesRootDiscr
import Definitions.hex_e8.hex_1f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusBasic
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_7d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMassUpperBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory NumberField IsDedekindDomain
open Formalism.MainNotions.StandardLattice (stdForm stdLat)
open Formalism.HermitianLatticesTheory (gmap isom genus)
open GlobalTheory
open GlobalTheory.StdMassBound
variable {E : Type} [Field E] [StarRing E] {n : ℕ}
variable [NumberField E]

theorem GlobalTheory.StdMassBound.selfDual_of_mem_genus {M : Submodule (𝓞 E) (Fin n → E)} (hM : M ∈ genus (stdForm E n) (stdLat E n))
    (y : Fin n → E) : y ∈ M ↔ ∀ x ∈ M, IsIntegral ℤ (∑ i, star (x i) * y i) := by sorry
