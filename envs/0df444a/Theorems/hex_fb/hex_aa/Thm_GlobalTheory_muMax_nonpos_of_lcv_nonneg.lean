-- Prove2me | Theorems.hex_fb.hex_aa.Thm_GlobalTheory_muMax_nonpos_of_lcv_nonneg
-- name    : GlobalTheory.muMax_nonpos_of_lcv_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:54:56.746185+00:00
-- url     : https://prove2.me/theorems/fbaa7683-d4ac-4283-a5ff-405965e0e316
-- title:
--   Global Theory: mu Max nonpos of lcv nonneg
-- statement:
--   The Global Theory construction uses the mu Max nonpos of lcv nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MuMaxNonposOfLcvNonneg.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MuMaxNonposOfLcvNonneg.lean#L13-L32

import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_0d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MuMaxNonposOfLcvNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues
open scoped Matrix ComplexOrder
open GlobalTheory
open Formalism.HN Formalism.LFunctionChainParameters.slopeLatticeData

theorem GlobalTheory.muMax_nonpos_of_lcv_nonneg : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (A : HLat K), (∀ v, IsUnit (A.X v).det) → A.L.FG → A.L ≠ ⊥ → (∀ N : Submodule (𝓞 K) A.V, N ≤ A.L → N ≠ ⊥ → 0 ≤ (Formalism.L2.GlobalTheoryTheory.HLatOps.withL A N).lcv) → A.muMax ≤ 0 := by sorry
