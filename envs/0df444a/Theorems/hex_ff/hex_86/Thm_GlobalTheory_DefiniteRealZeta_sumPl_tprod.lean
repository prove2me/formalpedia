-- Prove2me | Theorems.hex_ff.hex_86.Thm_GlobalTheory_DefiniteRealZeta_sumPl_tprod
-- name    : GlobalTheory.DefiniteRealZeta.sumPl_tprod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T15:58:40.327206+00:00
-- url     : https://prove2.me/theorems/ff860621-cf19-515e-8936-5f5b24c62c89
-- title:
--   Definite Real Zeta: sum Pl tprod
-- statement:
--   The Definite Real Zeta construction uses the sum Pl tprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleDoublingPeriodSecond.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleDoublingPeriodSecond.lean#L41-L47

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_2e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepIntertwinesAction
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOpenCompactAtInfinity
import Definitions.hex_a9.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanFiniteDimensional
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableThetaSumOfSchrodinger
import Definitions.hex_0e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleDoublingPeriodSecond
import Theorems.hex_f4.hex_8c.Thm_GlobalTheory_RealLift_Compare_sumPl_tprod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open GlobalTheory GlobalTheory.DefiniteRealZeta
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open Classical

theorem GlobalTheory.DefiniteRealZeta.sumPl_tprod {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V] (x : ι → V)
    (L : ι → Module.End ℂ V) (h : ∀ i, L i (x i) = 0) :
    GlobalTheory.RealLift.sumPl (V := fun _ : ι => V) L (PiTensorProduct.tprod ℂ x) = 0 := by sorry
