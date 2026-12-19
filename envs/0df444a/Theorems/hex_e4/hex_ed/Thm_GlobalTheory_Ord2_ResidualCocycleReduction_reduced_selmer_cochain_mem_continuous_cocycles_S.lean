-- Prove2me | Theorems.hex_e4.hex_ed.Thm_GlobalTheory_Ord2_ResidualCocycleReduction_reduced_selmer_cochain_mem_continuous_cocycles_S
-- name    : GlobalTheory.Ord2.ResidualCocycleReduction.reduced_selmer_cochain_mem_continuous_cocycles_S
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:59:05.676213+00:00
-- url     : https://prove2.me/theorems/e4ed7646-9a35-5b2f-a8d1-c2eb448613c6
-- title:
--   Residual Cocycle Reduction: reduced selmer cochain mem continuous cocycles S
-- statement:
--   The Residual Cocycle Reduction construction uses the reduced selmer cochain mem continuous cocycles S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ReducedSelmerCochainMemContinuousCocyclesOfCont.lean#L74-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ReducedSelmerCochainMemContinuousCocyclesOfCont.lean#L74-L94

import Mathlib
import Definitions.hex_12.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResPlaneSmulEqZero
import Definitions.hex_eb.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralGaloisRepLocallyConstantModPrimePowStatement
import Definitions.hex_ef.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducedSelmerCochainMemContinuousCocyclesOfCont
import Theorems.hex_c1.hex_dd.Thm_Formalism_FourierDecayAlt_P_Qx5_Z1
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.ResidualCocycleReduction
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.ResidualCocycleReduction.reduced_selmer_cochain_mem_continuous_cocycles_S (c : Coef l) (W : R2 Ω l) (S : Finset Pl) (A : ValuationSubring Ω)
    (hO : ∀ s i j, mat W s i j ∈ c.O) (hN : ∀ a ∈ (toGS Ω (S : Set Pl)).ker, W a = 1)
    (hlc : ∀ (n : ℕ) (s : G ℚ Ω), ∀ᶠ t in nhds s, ∀ i j, ∃ o ∈ c.O, mat W t i j - mat W s i j = (l : Qbar l) ^ n * o)
    {z : G ℚ Ω → Fin 2 → Qbar l} (hz : z ∈ divSelCoc c W S A) {y : Fin 2 → Qbar l} (hy : VecE c y)
    (hzy : ∀ s i, (l : Qbar l) * z s i - (mat W s *ᵥ y - y) i ∈ c.O) :
    descS S (resCoc c W z y) ∈ Z1 (resRep c W hO S hN) := by sorry
