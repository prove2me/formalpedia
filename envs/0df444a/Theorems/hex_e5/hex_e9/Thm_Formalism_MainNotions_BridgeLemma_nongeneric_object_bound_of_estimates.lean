-- Prove2me | Theorems.hex_e5.hex_e9.Thm_Formalism_MainNotions_BridgeLemma_nongeneric_object_bound_of_estimates
-- name    : Formalism.MainNotions.BridgeLemma.nongeneric_object_bound_of_estimates
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:11:08.191082+00:00
-- url     : https://prove2.me/theorems/e5e9f2d2-fc98-578e-9ea8-2a1ee6930b71
-- title:
--   Bridge Lemma: nongeneric object bound of estimates
-- statement:
--   The Bridge Lemma construction uses the nongeneric object bound of estimates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L473-L511
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L473-L511

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open scoped ENNReal
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.BridgeLemma.nongeneric_object_bound_of_estimates {D : D7} (large₂ : SizeData₂ D) (h : UniformConstantsAndStatements.LargenessConstants) {u u' : D.what₂.Word} {Cn : ℝ} {X : TermTie D}
    (Y : LoopTie D large₂ X u u' Cn) (μsec : D.what₂.Tau → ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ)
    (hsec : ∀ τ, Formalism.QuantumDeterminants.IsSection D.R.k D.R.rS (Y.W τ).z (Y.W τ).z' (μsec τ))
    {CM Ce secondBesselConstant S gain K A Cb : ℝ} (hH : UniformConstantsAndStatements.Hyp D large₂ h) (h8 : UniformConstantsAndStatements.adm8 D large₂ h CM Ce) (h7b : UniformConstantsAndStatements.ConjugateSelfDualCharacter D secondBesselConstant)
    (O : NGObj D u u') (h1 : StepClass O S)
    (h24 : ∀ cInf constP dens, MainCount D u u' CM cInf constP dens →
      StepMean O (gain * large₂.sc.b ^ (K * (D.R.m : ℝ) ^ 4 * (D.R.f : ℝ))) (cInf * ∏' p, constP p)
        (A * ((D.R.rS : ℝ) + 1) ^ 2))
    (hB : StepB O (A * ((D.R.rS : ℝ) + 1) ^ 2) (Real.exp (Cb * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L))
      (∏ τ, MMv D u u' (Y.A τ) (μsec τ)))
    (hgain : 0 ≤ gain) (hK : 0 ≤ K) (hCB2 : 1 ≤ secondBesselConstant) (hCn : 0 ≤ Cn) (hCM : 0 ≤ CM)
    (he0 : 0 ≤ eSum D Ce) (he : eSum D Ce ≤ 1) :
    gaG D * S ≤ gain * Real.exp ((K + Cb + Real.log secondBesselConstant + 2 * Cn + CM + 1) * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) *
      ((D.duS u : ℝ) * (D.duS u' : ℝ)) / D.what₂.Dstar := by sorry
