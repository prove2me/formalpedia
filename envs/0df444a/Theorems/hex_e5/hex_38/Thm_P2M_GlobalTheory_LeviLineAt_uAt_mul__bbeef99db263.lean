-- Prove2me | Theorems.hex_e5.hex_38.Thm_P2M_GlobalTheory_LeviLineAt_uAt_mul__bbeef99db263
-- name    : P2M_GlobalTheory_LeviLineAt_uAt_mul__bbeef99db263
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:51:50.890079+00:00
-- url     : https://prove2.me/theorems/e538add3-b97e-593c-aa6b-a727edec387f
-- title:
--   P2 M Global Theory Levi Line At u At mul  bbeef99db263: P2 M Global Theory Levi Line At u At mul  bbeef99db263
-- statement:
--   The P2 M Global Theory Levi Line At u At mul  bbeef99db263 construction uses the P2 M Global Theory Levi Line At u At mul  bbeef99db263 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicEigenlineLocalSplit.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicEigenlineLocalSplit.lean#L18-L23

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_47.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryEigenIsotropicVectorLocalStatement
import Definitions.hex_f6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalTorusFactorizationStatement
import Definitions.hex_ca.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicEigenlineLocalSplit
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviLineAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_LeviLineAt_uAt_mul__bbeef99db263 {σ : E →ₐ[F] E} {d : ℕ} {W : Spc F E d} {v : Pl F} {g h : UA σ W.J}
    (hg : g ∈ UAt σ W (evFin F v)) (hh : h ∈ UAt σ W (evFin F v)) : g * h ∈ UAt σ W (evFin F v) := by sorry

alias «GlobalTheory».«LeviLineAt».«uAt_mul'» := P2M_GlobalTheory_LeviLineAt_uAt_mul__bbeef99db263
