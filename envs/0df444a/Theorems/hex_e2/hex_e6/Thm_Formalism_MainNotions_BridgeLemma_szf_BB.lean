-- Prove2me | Theorems.hex_e2.hex_e6.Thm_Formalism_MainNotions_BridgeLemma_szf_BB
-- name    : Formalism.MainNotions.BridgeLemma.szf_BB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:03:58.905505+00:00
-- url     : https://prove2.me/theorems/e2e6f3d5-6995-56c0-b12b-8003d53a8aa8
-- title:
--   Bridge Lemma: szf BB
-- statement:
--   The Bridge Lemma construction uses the szf BB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBoundOfNorms.lean#L449-L490
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBoundOfNorms.lean#L449-L490

import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_6b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmRingIdempotentUnitRatioIdentity
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open scoped nonZeroDivisors NumberField

theorem Formalism.MainNotions.BridgeLemma.szf_BB {D : D7} {large₂ : SizeData₂ D} {C0 C' Cl Cg cb Cu cT CT C4 : ℝ}
    (hh : LocalBesselAndTopKernel.hyp D large₂ C0 C' Cl Cg cb Cu cT CT) (h2e : LocalBesselAndTopKernel.BesselBoundOneSlotDifference D C4)
    (u u' : D.what₂.Word) (l : ℕ) (hl1 : 1 ≤ l) (hl2 : l ≤ D.R.k - 2)
    (hne : ∀ τ, uOne D u τ (l + 1) ≠ uOne D u' τ (l + 1)) (x : D.what₂.Tau → LocalDataRealPlace D) (hx : IsLocC D u u' l x)
    (n4 : ℕ) (hn4 : C4 ≤ n4) (hI : 5 / 2 ≤ (D.s.Del : ℝ) / 2) (hN3' : 5 / 2 ≤ NA D ^ 3)
    (hN3 : NA D ^ 3 ≤ (D.s.Del : ℝ) / 2) :
    (∀ τ, 0 < gg D ^ D.R.m * supBe D D.host.ka (Tr D u) (Tr D u') (x τ) (Set.Icc (x τ).a (x τ).b) ∧
      gg D ^ D.R.m * supBe D D.host.ka (Tr D u) (Tr D u') (x τ) (Set.Icc (x τ).a (x τ).b) ≤
        1 * tV D u u' τ * Real.sqrt ((D.R.k ^ (2 * n4) : ℕ) : ℝ)) ∧
    (∀ τ, 0 < gg D ^ D.R.m * supBe D D.host.ka (Tr D u) (Tr D u') (x τ) (Set.Icc (x τ).a1 (x τ).b1) ∧
      gg D ^ D.R.m * supBe D D.host.ka (Tr D u) (Tr D u') (x τ) (Set.Icc (x τ).a1 (x τ).b1) ≤
        1 * tV D u u' τ * Real.sqrt ((D.R.k ^ (2 * n4) : ℕ) : ℝ) * Real.sqrt (NA D ^ 3 / D.s.Del)) := by sorry
