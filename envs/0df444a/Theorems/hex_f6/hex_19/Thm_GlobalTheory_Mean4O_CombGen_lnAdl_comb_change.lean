-- Prove2me | Theorems.hex_f6.hex_19.Thm_GlobalTheory_Mean4O_CombGen_lnAdl_comb_change
-- name    : GlobalTheory.Mean4O.CombGen.lnAdl_comb_change
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:43:31.113194+00:00
-- url     : https://prove2.me/theorems/f6197120-5cd3-5b7c-8e0b-d93437e8898f
-- title:
--   Comb Gen: ln Adl comb change
-- statement:
--   The Comb Gen construction uses the ln Adl comb change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogAdelicMetricDivisorRelation.lean#L88-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogAdelicMetricDivisorRelation.lean#L88-L127

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_44.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOnLineGram
import Definitions.hex_08.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAdelicMetricDivisorRelation
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O
set_option autoImplicit false
noncomputable section
open GlobalTheory.Mean4O.CombGen

theorem GlobalTheory.Mean4O.CombGen.lnAdl_comb_change : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (ι : Type) [Fintype ι] (Mb : Adl (cxSt F) Y) (ρ : ι → Adl (cxSt F) Y) (q : ℕ) (b : ι → ℤ) (σ : F →+* ℂ) (z : Pts Y σ) (gz : ℝ) (fM : Y.Fn) (f : ι → Y.Fn), PosAt (Mb.m σ) z → (∀ i, PosAt ((ρ i).m σ) z) → (q : ℝ) * lnAdl Mb σ z = Real.log ‖ratVal (genAt Mb.D (under z) ^ q / ∏ i, genAt (ρ i).D (under z) ^ b i) z‖ + ∑ i, (b i : ℝ) * lnAdl (ρ i) σ z - q * ((Mb.n : ℕ) : ℝ) * gz → Mb.D.GeneratesAt (under z) fM → (∀ i, (ρ i).D.GeneratesAt (under z) (f i)) → UnitAt (under z) (genAt Mb.D (under z) ^ q / ∏ i, genAt (ρ i).D (under z) ^ b i) → UnitAt (under z) (fM ^ q / ∏ i, f i ^ b i) → (q : ℝ) * lnN (Mb.m σ) fM z = Real.log ‖ratVal (fM ^ q / ∏ i, f i ^ b i) z‖ + ∑ i, (b i : ℝ) * lnN ((ρ i).m σ) (f i) z - q * ((Mb.n : ℕ) : ℝ) * gz + ((q : ℝ) * ((Mb.n : ℕ) : ℝ) * Mb.ci (InfinitePlace.mk σ) - ∑ i, (b i : ℝ) * (((ρ i).n : ℕ) : ℝ) * (ρ i).ci (InfinitePlace.mk σ)) := by sorry
