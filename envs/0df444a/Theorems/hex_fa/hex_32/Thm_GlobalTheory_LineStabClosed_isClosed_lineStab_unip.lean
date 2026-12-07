-- Prove2me | Theorems.hex_fa.hex_32.Thm_GlobalTheory_LineStabClosed_isClosed_lineStab_unip
-- name    : GlobalTheory.LineStabClosed.isClosed_lineStab_unip
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:12:29.281796+00:00
-- url     : https://prove2.me/theorems/fa327889-5555-5c40-af33-cafe4a176666
-- title:
--   Line Stab Closed: is Closed line Stab unip
-- statement:
--   The Line Stab Closed construction uses the is Closed line Stab unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineStabilizerClosed.lean#L39-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineStabilizerClosed.lean#L39-L88

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_7e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineStabilizerClosed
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LineStabClosed
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (F E)

theorem GlobalTheory.LineStabClosed.isClosed_lineStab_unip (σ : E →ₐ[F] E) (n n₁ : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (x : Fin n → E) (ι : Matrix (Fin n) (Fin n₁) E) (hx : x ≠ 0) :
    IsClosed (GlobalTheory.IwLine.lineStab σ J x : Set (UA σ J)) ∧
    IsClosed {u : UA σ J | mat u *ᵥ incV F x = incV F x ∧
      ∀ z, ∃ a : AE F E, mat u *ᵥ (incM F ι *ᵥ z) = incM F ι *ᵥ z + a • incV F x} := by sorry
