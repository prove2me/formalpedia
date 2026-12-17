-- Prove2me | Theorems.hex_ed.hex_e4.Thm_GlobalTheory_LogPole_exists_away_sub
-- name    : GlobalTheory.LogPole.exists_away_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:29:26.208491+00:00
-- url     : https://prove2.me/theorems/ede46e03-eaab-575b-bd34-b6f34a72dcb3
-- title:
--   Log Pole: exists away sub
-- statement:
--   The Log Pole construction uses the exists away sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBigCellPointBasicOpenAffineSpaceCoords.lean#L74-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBigCellPointBasicOpenAffineSpaceCoords.lean#L74-L108

import Mathlib
import Definitions.hex_09.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBaseFrame
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_0c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenCellChoose
import Definitions.hex_ba.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBigCellSectionOverBasicOpenInteriorStatement
import Definitions.hex_dd.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBigCellPointBasicOpenAffineSpaceCoords
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.LogPole

theorem GlobalTheory.LogPole.exists_away_sub {R : Type} [CommRing R] (c : R) (O : (Sp (Localization.Away c)).Opens)
    (p : Sp (Localization.Away c)) (hp : p ∈ O) :
    ∃ (h : R) (ι : Localization.Away c →+* Localization.Away (c * h)), ¬ IsNilpotent (c * h) ∧
      (∀ x, ι (algebraMap R _ x) = algebraMap R _ x) ∧ ⊤ ≤ spMap ι ⁻¹ᵁ O := by sorry
