-- Prove2me | Theorems.hex_f9.hex_f8.Thm_P2M_PositivityTheory_Rg_BcB_E_E3_asm_type__6d866fa211ee
-- name    : P2M_PositivityTheory_Rg_BcB_E_E3_asm_type__6d866fa211ee
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:52:26.490765+00:00
-- url     : https://prove2.me/theorems/f9f80ca9-5a97-548a-9a25-39a5cde6393f
-- title:
--   P2 M Positivity Theory Rg Bc B E E3 asm type  6d866fa211ee: P2 M Positivity Theory Rg Bc B E E3 asm type  6d866fa211ee
-- statement:
--   The P2 M Positivity Theory Rg Bc B E E3 asm type  6d866fa211ee construction uses the P2 M Positivity Theory Rg Bc B E E3 asm type  6d866fa211ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/StableEigenspaces/StableHulls/IsStableHull.lean#L51-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/StableEigenspaces/StableHulls/IsStableHull.lean#L51-L72

import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_e7.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_StableHulls_IsStableHull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3 PositivityTheory.Rg.BcB.E.E3.asm
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem P2M_PositivityTheory_Rg_BcB_E_E3_asm_type__6d866fa211ee {K₁ : Subgroup (GL (Fin a) (Af E))} {K₂ : Subgroup (GL (Fin b) (Af E))}
    {W₁ : Submodule ℂ (Kinf E a → ℂ)} {W₂ : Submodule ℂ (Kinf E b → ℂ)} {F : H E a b → ℂ}
    (hF : SpectralAccumulation.TypeH K₁ K₂ W₁ W₂ F) (y : GA E a) :
    (∀ u ∈ K₂, ∀ x, F (y, x * finGL E b u) = F (y, x)) ∧
      ∀ x, (fun k : Kinf E b => F (y, x * infGL E b (Unitary.toUnits k))) ∈ W₂ := by sorry

alias «PositivityTheory».«Rg».«BcB».«E».«E3».«asm».«type₂» := P2M_PositivityTheory_Rg_BcB_E_E3_asm_type__6d866fa211ee
