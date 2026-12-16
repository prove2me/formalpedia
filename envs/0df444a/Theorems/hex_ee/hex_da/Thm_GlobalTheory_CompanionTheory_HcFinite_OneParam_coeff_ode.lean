-- Prove2me | Theorems.hex_ee.hex_da.Thm_GlobalTheory_CompanionTheory_HcFinite_OneParam_coeff_ode
-- name    : GlobalTheory.CompanionTheory.HcFinite.OneParam.coeff_ode
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:32:12.638464+00:00
-- url     : https://prove2.me/theorems/eedae9d3-d82a-5cf1-8a78-89b29860fd46
-- title:
--   One Param: coeff ode
-- statement:
--   The One Param construction uses the coeff ode property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteCoefficientSpaceAnnihilatingPolynomial.lean#L120-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteCoefficientSpaceAnnihilatingPolynomial.lean#L120-L138

import Mathlib
import Definitions.hex_4d.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IoInjective
import Definitions.hex_63.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SkewOfCommute
import Definitions.hex_4e.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteCoefficientSpaceAnnihilatingPolynomial
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct Topology InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HcFinite GlobalTheory.CompanionTheory.HcFinite.OneParam

theorem GlobalTheory.CompanionTheory.HcFinite.OneParam.coeff_ode : ∀ (K W : Type) [Group K] [TopologicalSpace K] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ K W), GlobalTheory.Published.AutFin.IsContRep ρ → ∀ s : ℝ → K, Continuous s → s 0 = 1 → (∀ a b, s (a + b) = s a * s b) → ∃ m : Polynomial ℂ, m ≠ 0 ∧ ∀ f ∈ GlobalTheory.Published.AutFin.coeffSpan ρ, ∀ k : K, ∑ j ∈ Finset.range (m.natDegree + 1), m.coeff j * iteratedDeriv j (fun t : ℝ => f (k * s t)) 0 = 0 := by sorry
