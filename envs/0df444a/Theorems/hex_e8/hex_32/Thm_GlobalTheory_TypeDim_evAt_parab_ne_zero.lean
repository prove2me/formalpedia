-- Prove2me | Theorems.hex_e8.hex_32.Thm_GlobalTheory_TypeDim_evAt_parab_ne_zero
-- name    : GlobalTheory.TypeDim.evAt_parab_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:20:27.435779+00:00
-- url     : https://prove2.me/theorems/e832c6af-b53b-47d5-b610-debd1843b3fd
-- title:
--   Type Dim: ev At parab ne zero
-- statement:
--   The Type Dim construction uses the ev At parab ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EvAtParabNeZero.lean#L107-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EvAtParabNeZero.lean#L107-L111

import Mathlib
import Definitions.hex_e3.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DepthZeroGoodLines
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOne
import Definitions.hex_68.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvAtParabNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.CuspidalSupportClasses ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.TypeDim
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {r t : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {σ : Representation ℂ (GL (Fin r) k) V} {χW χV : kˣ →* ℂˣ}

theorem GlobalTheory.TypeDim.evAt_parab_ne_zero (p : parab k (part r t)) (g : GL (Fin (r + t)) k) (f : LiftSp t σ χW χV)
    (h : evAt t σ χW χV (p * g) f ≠ 0) : evAt t σ χW χV g f ≠ 0 := by sorry
