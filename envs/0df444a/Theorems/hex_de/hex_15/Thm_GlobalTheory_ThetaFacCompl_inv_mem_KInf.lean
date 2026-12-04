-- Prove2me | Theorems.hex_de.hex_15.Thm_GlobalTheory_ThetaFacCompl_inv_mem_KInf
-- name    : GlobalTheory.ThetaFacCompl.inv_mem_KInf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:12:01.446928+00:00
-- url     : https://prove2.me/theorems/de151cc6-484f-5fb6-a309-08385e7bc74d
-- title:
--   Theta Fac Compl: inv mem KInf
-- statement:
--   The Theta Fac Compl construction uses the inv mem KInf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOfMemSpanImage.lean#L146-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOfMemSpanImage.lean#L146-L160

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFacCompl
open scoped ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}

theorem GlobalTheory.ThetaFacCompl.inv_mem_KInf (τ : ∀ w : InfinitePlace F, EmbOver E w) {k : UA σ W.J} (hk : k ∈ KInf σ W τ) :
    k⁻¹ ∈ KInf σ W τ := by sorry
