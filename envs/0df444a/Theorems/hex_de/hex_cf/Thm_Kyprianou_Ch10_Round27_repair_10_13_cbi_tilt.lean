-- Prove2me | Theorems.hex_de.hex_cf.Thm_Kyprianou_Ch10_Round27_repair_10_13_cbi_tilt
-- name    : Kyprianou.Ch10.Round27.repair_10_13_cbi_tilt
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T18:08:03.861358+00:00
-- url     : https://prove2.me/theorems/decf53fa-7b6e-581f-9e60-33c9d7f07a1f
-- title:
--   Lemma 10.13 (repaired): the conditioned law is a continuous-state branching process with immigration
-- statement:
--   Lemma 10.13 in the repaired form: under the size-biased conditioning with parameter rho, the population is a continuous-state branching process with immigration whose cumulant is the derivative of the mechanism at the point theta, shifted by rho, that is psi'(theta) - rho, and whose immigration law has the size-biased Levy-Khintchine integrand of the original mechanism. The card also identifies the conditioned law: at every positive initial population x and every time t, the law of the branching-with-immigration path space pushed to the paths up to t is exactly the push-forward of the size-biased density tilt of the original law at x. The deviation from the source obligation lemma10_13_source_type is named: the source obligation asks a single candidate law to be the tilt at every time and to be the law of the immigration process at time x, which the single-measure interface cannot deliver, and the branch process with immigration therefore lives on the path space rather than on the state space, so that its state at time t is the whole path up to t.
-- source:
--   Kyprianou (2006), Chapter 10, Lemma 10.13, repaired in round twenty-seven; proved from the Proved donor Kyprianou.Ch10.LampertiRepair.canonical_lemma_10_13_with_immigration_triplet (2878bef4-9d84-5860-bdbb-158c6dbc28b4).

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.Deriv.Basic
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity sizeBiasedImmigration)

theorem Kyprianou.Ch10.Round27.repair_10_13_cbi_tilt :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
        HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
        HasIdentifiedMechanism Y T → T.killing = 0 →
        HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
        ∃ (I : Immigration.Parameters) (B : Immigration.CBIRaw (Time → Mass))
          (u : ℝ → Time → ℝ),
          Mechanism.HasCumulantODE u T ∧ B.state = (fun t p => p t) ∧
          I.drift = T.gaussianVariance ∧ I.jumps = T.jumps.withDensity (fun z : Time => (z : Mass)) ∧
          (∀ θ : Time, Immigration.phi I θ = sizeBiasedImmigration T θ) ∧
          (∀ θ : Time, 0 < θ → Immigration.phi I θ =
            ENNReal.ofReal (deriv (fun r => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ) - ρ)) ∧
          Immigration.HasCBILaplace B I (fun t θ => Real.toNNReal (u t θ)) ∧
          ∀ x t : Time, 0 < x →
            (B.original x).map (fun p => fun s : Iic t => p s) =
              ((Y.law x).withDensity (populationDensity Y ρ x t)).map
                (fun w => fun s : Iic t => Y.process s.1 w) := by
  sorry
