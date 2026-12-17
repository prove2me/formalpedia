-- Prove2me | Theorems.hex_f1.hex_6f.Thm_GlobalTheory_T_log_adelic_metric_divisor_relation
-- name    : GlobalTheory.T.log_adelic_metric_divisor_relation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:20:15.970901+00:00
-- url     : https://prove2.me/theorems/f16fbd33-d02a-5f51-bf29-bdb815d0582e
-- title:
--   T: log adelic metric divisor relation
-- statement:
--   The T construction uses the log adelic metric divisor relation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogAdelicMetricDivisorRelationStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogAdelicMetricDivisorRelationStatement.lean#L8-L9

import Mathlib
import Definitions.hex_08.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAdelicMetricDivisorRelation
import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_d5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAdelicMetricDivisorRelationStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.log_adelic_metric_divisor_relation : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (ι : Type) [Fintype ι] (Mb : Adl (cxSt F) Y) (ρ : ι → Adl (cxSt F) Y) (q : ℕ) (b : ι → ℤ) (σ : F →+* ℂ) (z : Pts Y σ) (gz : ℝ) (fM : Y.Fn) (f : ι → Y.Fn), PosAt (Mb.m σ) z → (∀ i, PosAt ((ρ i).m σ) z) → (q : ℝ) * lnAdl Mb σ z = Real.log ‖ratVal (genAt Mb.D (under z) ^ q / ∏ i, genAt (ρ i).D (under z) ^ b i) z‖ + ∑ i, (b i : ℝ) * lnAdl (ρ i) σ z - q * ((Mb.n : ℕ) : ℝ) * gz → Mb.D.GeneratesAt (under z) fM → (∀ i, (ρ i).D.GeneratesAt (under z) (f i)) → UnitAt (under z) (genAt Mb.D (under z) ^ q / ∏ i, genAt (ρ i).D (under z) ^ b i) → UnitAt (under z) (fM ^ q / ∏ i, f i ^ b i) → (q : ℝ) * lnN (Mb.m σ) fM z = Real.log ‖ratVal (fM ^ q / ∏ i, f i ^ b i) z‖ + ∑ i, (b i : ℝ) * lnN ((ρ i).m σ) (f i) z - q * ((Mb.n : ℕ) : ℝ) * gz + ((q : ℝ) * ((Mb.n : ℕ) : ℝ) * Mb.ci (InfinitePlace.mk σ) - ∑ i, (b i : ℝ) * (((ρ i).n : ℕ) : ℝ) * (ρ i).ci (InfinitePlace.mk σ)) := by sorry
