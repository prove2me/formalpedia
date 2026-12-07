-- Prove2me | Theorems.hex_e4.hex_98.Thm_GlobalTheory_ConeTateSupp_trace_mul_dual
-- name    : GlobalTheory.ConeTateSupp.trace_mul_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:34:59.688137+00:00
-- url     : https://prove2.me/theorems/e4984655-f836-5447-9618-e416f293331e
-- title:
--   Cone Tate Supp: trace mul dual
-- statement:
--   The Cone Tate Supp construction uses the trace mul dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATripleMatchedCompare.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATripleMatchedCompare.lean#L18-L33

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_35.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaReal
import Definitions.hex_af.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleMatchedCompare
import Theorems.hex_9e.hex_4c.Thm_GlobalTheory_XTermSupp_trace_mul_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeTateSupp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ConeTateSupp.trace_mul_dual {m : ℕ} (b₀ : Module.Basis (Fin m) F E) (i : Fin m) : ∃ c : E, ∀ x : AE F E,
    Algebra.trace (AF F) (AE F E) (x * inclR (F := F) (AF F) c) = (Algebra.TensorProduct.basis (AF F) b₀).equivFun x i := by sorry
