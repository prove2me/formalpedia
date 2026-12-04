-- Prove2me | Theorems.hex_ea.hex_b7.Thm_GlobalTheory_PosBaseChange_exists_hasNonzeroSec
-- name    : GlobalTheory.PosBaseChange.exists_hasNonzeroSec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:32:39.482639+00:00
-- url     : https://prove2.me/theorems/eab79348-7da1-5b90-947b-68975744d821
-- title:
--   Pos Base Change: exists has Nonzero Sec
-- statement:
--   The Pos Base Change construction uses the exists has Nonzero Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemNonzeroLocusFormMap.lean#L82-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemNonzeroLocusFormMap.lean#L82-L123

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_9f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNonzeroLocusFormMap
import Theorems.hex_8e.hex_a3.Thm_GlobalTheory_IsAmpleLB_exists_hasNonzeroSec
import Theorems.hex_1a.hex_6a.Thm_GlobalTheory_IsPsEff_exists_hasNonzeroSec
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory GlobalTheory.PosBaseChange
variable {k : Type} [Field k] {X Y : Scheme.{0}} [Algebra k Γ(X, ⊤)] {H H' L M : LB X}

theorem GlobalTheory.PosBaseChange.exists_hasNonzeroSec [IsProper (strHom k X)] (hH : IsAmpleLB H) (hM : M.IsLB) {Z : Closeds X}
    (hi : IsIrreducible (Z : Set X)) (hd : topologicalKrullDim (Z : Set X) ≤ 1)
    (hp : IsCompleteCurve k Z → 0 < interNumRed k Z ![M]) :
    ∃ r, 1 ≤ r ∧ HasNonzeroSec ((lbPow M r).pull (redι Z)) := by sorry
