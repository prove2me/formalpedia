-- Prove2me | Theorems.hex_f3.hex_2f.Thm_GlobalTheory_Mean4O_Deg_one
-- name    : GlobalTheory.Mean4O.Deg.one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:44:45.912386+00:00
-- url     : https://prove2.me/theorems/f32f6165-70db-517e-9718-dcda18130baa
-- title:
--   Deg: one
-- statement:
--   The Deg construction uses the one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialChartContDiffAtTwo.lean#L217-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialChartContDiffAtTwo.lean#L217-L315

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.Deg

theorem GlobalTheory.Mean4O.Deg.one {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X)
    {W : Type} [AddCommGroup W] [Module ℝ W] (th : W → LocPot X) (a Om : LocPot X) (hth : ∀ u, IsPotential A (th u))
    (ha : IsPotential A a) (hOm : IsPotential A Om) (hadd : ∀ v w, LeviEq A (th (v + w)) (th v + th w))
    (hsmul : ∀ (t : ℝ) v, LeviEq A (th (t • v)) ((th v).rsmul t)) (Dm : W → Prop)
    (hnef : ∀ u, Dm u → ∀ ε : ℝ, 0 < ε → ∃ g, A.Smooth g ∧ IsPsh A (th u + Om.rsmul ε + LocPot.ofFun g))
    (hap : IsPsh A a) (d : W) (k : ℝ) (g : X → ℝ) (L : LocPot X) (sc : X → X → ℂ) (n : ℕ) (m : Fin n → ℕ)
    (Z : Fin n → Set X) (hk : 0 < k) (hg : A.Smooth g) (hL : IsPotential A L) (hs : IsSection A L sc)
    (hZ : IsSNC A L sc m Z) (hl : LeviEq A L ((th d + a.rsmul (-1)).rsmul k + LocPot.ofFun g)) (u : W) :
    (∀ s : ℝ, 0 ≤ s → Dm u → Dm (u - s • d) →
      0 ≤ mInt A (fun _ => th (u - s • d) + a.rsmul s + LocPot.ofFun fun _ => 0) (fun _ => 1) ∧
      mInt A (fun _ => th (u - s • d) + a.rsmul s + LocPot.ofFun fun _ => 0) (fun _ => 1) ≤
        mInt A (fun _ => th u) fun _ => 1) ∧
    Tendsto (fun s : ℝ => mInt A (fun _ => th (u - s • d) + a.rsmul s + LocPot.ofFun fun _ => 0) fun _ => 1) (𝓝 0)
      (𝓝 (mInt A (fun _ => th u) fun _ => 1)) := by sorry
