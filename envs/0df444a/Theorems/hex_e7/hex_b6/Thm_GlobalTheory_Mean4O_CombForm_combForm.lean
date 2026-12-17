-- Prove2me | Theorems.hex_e7.hex_b6.Thm_GlobalTheory_Mean4O_CombForm_combForm
-- name    : GlobalTheory.Mean4O.CombForm.combForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:00:27.12249+00:00
-- url     : https://prove2.me/theorems/e7b69de3-11c7-5df8-b3b0-aa7f1eae2e81
-- title:
--   Comb Form: comb Form
-- statement:
--   The Comb Form construction uses the comb Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjInvariantNormPotentialComb.lean#L22-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjInvariantNormPotentialComb.lean#L22-L94

import Mathlib
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PnPosOfGeneratesAt
import Definitions.hex_2c.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetWeightIsCInfOfPotentialStatement
import Definitions.hex_04.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetWeightIsConjOfConjNormsStatement
import Definitions.hex_02.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadFnCInfAtOfSmoothStatement
import Definitions.hex_07.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereIntegralInvariantHomeomorphTransportStatement
import Definitions.hex_2a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfMetWeightEqPotentialHoloStatement
import Definitions.hex_0a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPotentialTransportHomeomorphStatement
import Definitions.hex_ce.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviAtLinearCombinationPotentialStatement
import Definitions.hex_13.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjInvariantNormPotentialComb
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CxPts
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CombForm
open ReadsProj

theorem GlobalTheory.Mean4O.CombForm.combForm : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (e : ℕ) (M : Man e) (I : ManIs M Y) (ι : Type) [Fintype ι] (Δ : ι → Y.Dv) (m : ∀ i σ, C.Met Y σ (Δ i)) (n : ι → ℤ) (u : M.Fun) (P : M.Pot), (∀ i (σ σ' : F →+* ℂ) (y : Pts Y σ) (y' : Pts Y σ'), y'.1 = spMap (starRingEnd ℂ) ≫ y.1 → C.pn Y σ' (Δ i) (m i σ') (C.cx Y σ' (genAt (Δ i) (under y'))) y' = C.pn Y σ (Δ i) (m i σ) (C.cx Y σ (genAt (Δ i) (under y))) y) → M.Smooth u → (∀ a a' x x', (I.pt a' x').1 = spMap (starRingEnd ℂ) ≫ (I.pt a x).1 → u a' x' = u a x) → (∀ a, IsPotential (M.A a) (P a)) → (∀ a, ∃ Q : ι → LocPot (M.X a), (∀ i, IsPot (I.pt a) (m i _) (Q i) ∧ IsPotential (M.A a) (Q i)) ∧ ∀ j, ∀ y ∈ ((M.A a).chart j).target, ∀ w, leviAt (M.A a) (P a) j y w = ∑ i, (n i : ℝ) * leviAt (M.A a) (Q i) j y w + leviAt (M.A a) (LocPot.ofFun (u a)) j y w) → ∃ N : HermLB Y.str, ∀ (f : M.Fun) (g : ∀ σ : F →+* ℂ, Pts Y σ → ℝ), M.Smooth f → (∀ a x, g (I.ε a) (I.pt a x) = f a x) → chInt N e g = ∑ a, mInt (M.A a) (fun _ => P a) (f a) := by sorry
