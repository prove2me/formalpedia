-- Prove2me | Theorems.hex_ed.hex_de.Thm_GlobalTheory_Mem_Col2_trFr_apply
-- name    : GlobalTheory.Mem.Col2.trFr_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:46:36.915221+00:00
-- url     : https://prove2.me/theorems/edde20cc-3e0a-5412-be48-78ec8d973611
-- title:
--   Col2: tr Fr apply
-- statement:
--   The Col2 construction uses the tr Fr apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PredMemGamRanks.lean#L87-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PredMemGamRanks.lean#L87-L88

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_96.hex_4b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_FmZeroHLatEmpty
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_f5.hex_30.Def_Formalism_LocalToGlobal_Divisibility_Frames
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix
attribute [instance] GStep.finβ GStep.decβ GStep.grpG GStep.actD
variable {E K ι : Type} [Field E] [Field K] [Fintype ι] (emb : ι → E →+* K) (σ : K →+* ℂ) (n : ℕ)
variable {n}

theorem GlobalTheory.Mem.Col2.trFr_apply (γ : GL (Fin n) E) (c : Kˣ) (F : Fr emb σ n → ℂ) (y : Fr emb σ n) :
    trFr emb σ γ c F y = σ c * F (frMul emb σ γ⁻¹ y) := by sorry
