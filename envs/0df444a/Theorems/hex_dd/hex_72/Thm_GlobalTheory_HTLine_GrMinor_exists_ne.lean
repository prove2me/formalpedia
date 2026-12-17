-- Prove2me | Theorems.hex_dd.hex_72.Thm_GlobalTheory_HTLine_GrMinor_exists_ne
-- name    : GlobalTheory.HTLine.GrMinor.exists_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:44:18.280062+00:00
-- url     : https://prove2.me/theorems/dd72f222-9abf-57b2-b880-4769899566aa
-- title:
--   Gr Minor: exists ne
-- statement:
--   The Gr Minor construction uses the exists ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PresentationTangentCombination.lean#L15-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PresentationTangentCombination.lean#L15-L33

import Mathlib
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_df.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SuccessiveMinimaPositiveNorms
import Definitions.hex_4a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PresentationTangentCombination
import Theorems.hex_9b.hex_8c.Thm_GlobalTheory_ZH_PowSec_exists_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLine GlobalTheory.HTLine.GrMinor
open GlobalTheory.LineNorm

theorem GlobalTheory.HTLine.GrMinor.exists_ne {L : Type} [Field L] {g J : ℕ} (h : Fin J → Fin g → L)
    (hh : ∀ c : Fin g → L, (∀ j, ∑ i, h j i * c i = 0) → c = 0) {m : ℕ} (a : Fin m → Fin g → L)
    (ha : LinearIndependent L a) {k : ℕ} (hk : k ≤ m) :
    ∃ σ : Fin k → Fin J, ∑ s : Fin k → Fin g, (∏ i, h (σ i) (s i)) * minor a hk s ≠ 0 := by sorry
