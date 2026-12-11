-- Prove2me | Theorems.hex_ff.hex_07.Thm_Mata2024_Bridges_switchSingleTransitionRewardMean
-- name    : Mata2024.Bridges.switchSingleTransitionRewardMean
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:54:54.068203+00:00
-- url     : https://prove2.me/theorems/ff0757aa-c368-536d-aab9-5f4b17200a2a
-- title:
--   Switch Single Transition Reward Mean
-- statement:
--   Switch Single Transition Reward Mean. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.switchSingleTransitionRewardMean {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S)
    (v : ℝ→ℝ) (hmV : Measurable v) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : ∀ z, |v z| ≤ a+b*|z|)
    (i j : E) (hij : i ≠ j) (x : ℝ)
    (B R : ℝ≥0×(ℝ≥0→ℝ)→ℝ) (hmB : Measurable B) (hmR : Measurable R)
    (ρ : Policy Ω) (hρ : Admissible (S.single i) (S.q i+exitRate S i) x ρ)
    (hR : ∀ᵐ ω ∂S.Psingle i, ∀ t, R (t,fun s => (S.single i).X s ω) = ρ.R t ω)
    (hB : ∀ᵐ ω ∂S.Psingle i, ∀ T > (0:ℝ≥0),
       B (T,fun t => (S.single i).X t ω) =
         x+(S.single i).X T ω-leftLim (fun s : ℝ => ρ.L s.toNNReal ω) (T:ℝ)+
         leftLim (fun s : ℝ => ρ.R s.toNNReal ω) (T:ℝ)) :
    let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
    let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
    let p := S.rate i j / exitRate S i
    let μ := (ENNReal.ofReal p • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
    let w (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := Real.exp (-S.q i*(a.1:ℝ)) *
      v (B (a.1,a.2.1)+a.2.2)
    let H (u : ℝ) := ∫ z,v (u+z) ∂S.jumpLaw i j
    let U (t : ℝ) (ω : Ω) := Real.exp (-(S.q i+exitRate S i)*t) *
      H (reserve (S.single i) x ρ t.toNNReal ω)
    Integrable w μ ∧ (∫ a,w a ∂μ) = p*exitRate S i *
      fullOccupation (S.single i) (S.q i+exitRate S i) x ρ H ∧
    (∀ᵐ ω ∂S.Psingle i, IntegrableOn (fun t => U t ω) (Ici (0:ℝ))) ∧
      Integrable (fun ω => ∫ t in Ici (0:ℝ),U t ω) (S.Psingle i) ∧
    ∃ G : Ω×ℝ→ℝ, Measurable G ∧ Integrable G ((S.Psingle i).prod (volume.restrict (Ici (0:ℝ)))) ∧
      ∀ᵐ ω ∂S.Psingle i, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), G (ω,t) = U t ω := by sorry
